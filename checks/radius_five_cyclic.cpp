// Independent cyclic transfer count for the radius-five capped run profiles.
// Build with c++ -std=c++17 -O3 -Wall -Wextra -pedantic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

namespace {
constexpr int k=4, d=5, maxLength=42;
// Each fixed-start state counts a subset of a radius-five Hamming ball of
// length <=42; even the full size sum_{i=0..5} binom(42,i) fits uint32_t.
using Count=std::uint32_t;
using U64=std::uint64_t;

// start is the candidate bit before the first position. At completion it
// must equal the final candidate bit. j counts circular edges, e mismatches.
struct State { Count a[2][2][k+1][d+1]{}; };
State initial() {
  State s;
  for (int start=0; start<2; ++start) s.a[start][start][0][0]=1;
  return s;
}
State extend(const State& old, int centerBit) {
  State s;
  for (int start=0; start<2; ++start) {
    for (int bit=0; bit<2; ++bit) {
      const int miss=(bit!=centerBit);
      for (int j=0; j<=k; ++j) {
        for (int e=miss; e<=d; ++e) {
          Count ways=old.a[start][bit][j][e-miss];
          if (j>0) ways+=old.a[start][1-bit][j-1][e-miss];
          s.a[start][bit][j][e]=ways;
        }
      }
    }
  }
  return s;
}
Count close(const State& s) {
  Count count=0;
  for (int start=0; start<2; ++start)
    for (int j=0; j<=k; ++j)
      for (int e=0; e<=d; ++e) count+=s.a[start][start][j][e];
  return count;
}
Count sorted[maxLength+1][maxLength+1]{};
void sortedTable() {
  State zero=initial();
  for (int z=0; z<=maxLength; ++z) {
    State both=zero;
    for (int w=0; w+z<=maxLength; ++w) {
      sorted[w][z]=close(both);
      both=extend(both,1);
    }
    zero=extend(zero,0);
  }
}

struct Row {
  U64 profiles=0, ties=0, weightedOriginal=0, weightedSorted=0;
  Count minGap=std::numeric_limits<Count>::max(), maxGap=0;
  U64 firstMinCode=0;
};
// Independently matched against the linear-word proof program. The checksum
// weights every proper ordered profile, indexed by its base-three digits.
struct Expected { U64 profiles, ties, minGap, ordinary, sorted; };
constexpr std::array<Expected,6> expectedRows{{
  {5,4,0,146034,147330},
  {561,126,0,99941712,130248748},
  {6516,112,0,5890590052,18488118536},
  {59048,10,0,138750294100,2089849909458},
  {531441,0,80,1597533634098,217282835473002},
  {4782969,0,435,17369421502905,21488937934460670}
}};
std::array<Row,15> rows;
bool records=false;

void assess(int runs, int n, int w, U64 code, const State& current) {
  Count actual=close(current), expected=sorted[w][n-w];
  if (records) std::cout << runs << ' ' << code << ' ' << actual << ' ' << expected << '\n';
  if ((n==2*d+1)!=(actual==expected)) throw std::runtime_error("unexpected location of equality");
  if (actual>expected) throw std::runtime_error("negative gap");
  Count gap=expected-actual;
  auto& row=rows[runs];
  ++row.profiles;
  row.ties+=(gap==0);
  if (gap<row.minGap) { row.minGap=gap; row.firstMinCode=code; }
  row.maxGap=std::max(row.maxGap,gap);
  row.weightedOriginal+=(code+1)*(actual+1);
  row.weightedSorted+=(code+1)*(expected+1);
}

void visit(int runs, int n, int w, U64 code, const State& prefix, int limit) {
  if (runs>=4 && runs%2==0 && n>2*d && (!records || runs==limit)) assess(runs,n,w,code,prefix);
  if (runs==limit) return;
  int bit=runs%2;
  State next=prefix;
  for (int length=1; length<=3; ++length) {
    next=extend(next,bit);
    visit(runs+1,n+length,w+bit*length,3*code+length-1,next,limit);
  }
}
}

int main(int argc, char** argv) {
  records=argc==2 && std::string(argv[1])=="--records";
  if (argc>1 && !records) { std::cerr << "usage: radius_five_cyclic [--records]\n"; return 2; }
  std::ios_base::sync_with_stdio(false);
  sortedTable();
  if (records) {
    for (int m=4; m<=14; m+=2) visit(0,0,0,0,initial(),m);
  } else {
    visit(0,0,0,0,initial(),14);
  }
  auto& out=records ? std::cerr : std::cout;
  out << "runs profiles ties minGap maxGap firstMinCode weightedOriginal weightedSorted\n";
  for (int m=4; m<=14; m+=2) {
    const auto& r=rows[m];
    const auto& expected=expectedRows[(m-4)/2];
    if (r.profiles!=expected.profiles || r.ties!=expected.ties ||
        r.minGap!=expected.minGap || r.weightedOriginal!=expected.ordinary ||
        r.weightedSorted!=expected.sorted) throw std::runtime_error("verified row disagrees");
    out << m << ' ' << r.profiles << ' ' << r.ties << ' ' << r.minGap << ' '
        << r.maxGap << ' ' << r.firstMinCode << ' ' << r.weightedOriginal << ' '
        << r.weightedSorted << '\n';
  }
}
