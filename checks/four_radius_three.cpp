// C++17, no dependencies. Counts the radius-three finite cases in four-radius-three.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <random>
#include <string>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Word = std::uint64_t;

int pop(Word mask) { return __builtin_popcountll(mask); }
Word low(int n) { return (Word{1} << n) - 1; }

int size(const std::vector<int>& runs) {
  int n = 0;
  for (int length : runs) n += length;
  return n;
}

int weight(const std::vector<int>& runs) {
  int w = 0;
  for (std::size_t i = 0; i < runs.size(); i += 2) w += runs[i];
  return w;
}

Word center(const std::vector<int>& runs) {
  Word word = 0;
  int offset = 0;
  for (std::size_t i = 0; i < runs.size(); ++i) {
    if (i % 2 == 0) word |= low(runs[i]) << offset;
    offset += runs[i];
  }
  return word;
}

// Each occupied bit of the result indexes the edge from that bit to the next.
Word changes(Word word, int n) {
  return word ^ ((word >> 1) | ((word & 1) << (n-1)));
}

std::map<int, std::vector<Word>> flipBoundaries;
const std::vector<Word>& boundaries(int n) {
  auto [pos, inserted] = flipBoundaries.try_emplace(n);
  auto& masks = pos->second;
  if (inserted) {
    masks.push_back(0);
    for (int i=0; i<n; ++i) {
      Word first = Word{1} << i;
      masks.push_back(changes(first,n));
      for (int j=i+1; j<n; ++j) {
        Word second = first | (Word{1} << j);
        masks.push_back(changes(second,n));
        for (int k=j+1; k<n; ++k)
          masks.push_back(changes(second | (Word{1} << k),n));
      }
    }
  }
  return masks;
}

int volume(Word word, int n) {
  Word old = changes(word,n);
  int total = 0;
  for (Word delta : boundaries(n)) total += pop(old ^ delta) <= 4;
  return total;
}

std::map<std::pair<int,int>, int> sortedCache;
int sortedVolume(int w, int z) {
  auto key = std::make_pair(w,z);
  auto [pos, inserted] = sortedCache.try_emplace(key);
  if (inserted) pos->second = volume(low(w),w+z);
  return pos->second;
}

// At ten changes we must erase six distinct old edges. Three nonadjacent
// singleton vertices are necessary and sufficient. Cache by the singleton runs.
std::array<int,1024> tens;
int tenVolume(const std::vector<int>& runs) {
  int singles=0;
  for (int i=0; i<10; ++i) if (runs[i]==1) singles |= 1 << i;
  return tens[singles];
}

// Independent replay of the literal LINEAR cutoff. No masks, circle or
// singleton-run rule are used by this transfer.
struct Prefix {
  int a[2][5][4]{};
  bool empty=true;
};
Prefix extend(const Prefix& prefix, int symbol) {
  Prefix next;
  next.empty=false;
  if (prefix.empty) {
    for (int b=0; b<2; ++b) next.a[b][0][b!=symbol]=1;
    return next;
  }
  for (int last=0; last<2; ++last)
    for (int j=0; j<=4; ++j)
      for (int d=0; d<=3; ++d) {
        int count=prefix.a[last][j][d];
        for (int b=0; b<2; ++b) {
          int jj=j+(b!=last), dd=d+(b!=symbol);
          if (jj<=4 && dd<=3) next.a[b][jj][dd]+=count;
        }
      }
  return next;
}
int total(const Prefix& prefix) {
  int result=0;
  for (const auto& last : prefix.a)
    for (const auto& row : last)
      for (int count : row) result+=count;
  return result;
}
int linearVolume(const std::vector<int>& runs) {
  Prefix p;
  for (std::size_t i=0; i<runs.size(); ++i)
    for (int j=0; j<runs[i]; ++j) p=extend(p,i%2==0);
  return total(p);
}
std::set<std::pair<int,int>> checkedSorted;
void crossSorted(int w, int z) {
  if (checkedSorted.emplace(w,z).second && sortedVolume(w,z)!=linearVolume({w,z}))
    throw std::runtime_error("sorted word disagrees with linear DP");
}
struct Results {
  int profiles=0, slopes=0;
  int minGap=std::numeric_limits<int>::max(), minSlope=std::numeric_limits<int>::max();
};

void check(const std::vector<int>& runs, Results& out, const Prefix* verify) {
  const int m = static_cast<int>(runs.size()), n = size(runs), w = weight(runs);
  if (n<7) return;
  const int v = m==10 ? tenVolume(runs) : volume(center(runs),n);
  if (verify) {
    if (total(*verify)!=v) throw std::runtime_error("base disagrees with linear DP");
    crossSorted(w,n-w);
  }
  const int gap=sortedVolume(w,n-w)-v;
  if (gap<0) throw std::runtime_error("negative base gap");
  ++out.profiles;
  out.minGap=std::min(out.minGap,gap);
  if (m>=8) return;  // No admissible mask has a free block. Sorted slopes are nonnegative.
  for (int i=0; i<m; ++i) if (runs[i]==4) {
    auto longer=runs;
    ++longer[i];
    int ww=weight(longer);
    int extended=volume(center(longer),n+1);
    if (verify) {
      if (linearVolume(longer)!=extended) throw std::runtime_error("slope disagrees with linear DP");
      crossSorted(ww,n+1-ww);
    }
    int slope=sortedVolume(ww,n+1-ww)-extended-gap;
    if (slope<0) throw std::runtime_error("negative slope");
    ++out.slopes;
    out.minSlope=std::min(out.minSlope,slope);
  }
}

void profiles(std::vector<int>& runs, int pos, Results& result, const Prefix* verify) {
  if (pos==static_cast<int>(runs.size())) { check(runs,result,verify); return; }
  Prefix state;
  if (verify) state=*verify;
  for (int a=1; a<=4; ++a) {
    runs[pos]=a;
    if (verify) state=extend(state,pos%2==0);
    profiles(runs,pos+1,result,verify ? &state : nullptr);
  }
}

// A separate regression for the extrapolation, using only the literal word DP.
void checkExtensions() {
  std::mt19937 rng(491521);
  for (int t=0; t<2048; ++t) {
    int m=4+2*(t%4);
    std::vector<int> capped(m), actual(m);
    for (int i=0; i<m; ++i) capped[i]=1+static_cast<int>(rng()%4);
    capped[t%m]=4;
    capped[(t+1)%m]=4;
    actual=capped;
    auto sorted=[](const std::vector<int>& r) {
      return linearVolume({weight(r),size(r)-weight(r)});
    };
    int base=linearVolume(capped), sortedBase=sorted(capped);
    int predicted=base, sortedPredicted=sortedBase;
    for (int i=0; i<m; ++i) if (capped[i]==4) {
      auto unit=capped;
      ++unit[i];
      int extra=static_cast<int>(rng()%16);
      actual[i]+=extra;
      predicted+=extra*(linearVolume(unit)-base);
      sortedPredicted+=extra*(sorted(unit)-sortedBase);
    }
    if (linearVolume(actual)!=predicted || sorted(actual)!=sortedPredicted)
      throw std::runtime_error("affine extrapolation disagrees with the linear-word DP");
  }
}

int main(int argc, char** argv) {
  bool verify=argc==2 && std::string(argv[1])=="--cross-check";
  if (argc>1 && !verify) { std::cerr << "usage: four_radius_three [--cross-check]\n"; return 2; }
  Prefix empty;
  for (int singles=0; singles<1024; ++singles) {
    for (int triple=0; triple<1024; ++triple) {
      if ((triple & singles)!=triple || pop(triple)!=3) continue;
      if ((triple & (((triple << 1) & 1023) | (triple >> 9)))==0) ++tens[singles];
    }
  }
  for (int m : {4,6,8,10}) {
    Results result;
    std::vector<int> runs(m);
    profiles(runs,0,result,verify ? &empty : nullptr);
    std::cout << m << " runs: " << result.profiles << " bases, minimum gap " << result.minGap
              << ", " << result.slopes << " slopes";
    if (result.slopes) std::cout << ", minimum slope " << result.minSlope;
    std::cout << '\n';
  }
  if (verify) {
    checkExtensions();
    std::cout << "All base and unit-extension volumes agree with the linear-word DP.\n";
    std::cout << "The two affine evaluations also agree on 2048 longer profiles.\n";
  }
}
