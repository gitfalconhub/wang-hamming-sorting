// Complete finite certificate for cutoff four, radius four. C++17, no dependencies.
// c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/cutoff_four_radius_four.cpp -o /tmp/wang-r4
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using Word=std::uint64_t;
using Runs=std::vector<int>;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}
int length(const Runs& r) { return std::accumulate(r.begin(),r.end(),0); }
int ones(const Runs& r) {
    int w=0;
    for (std::size_t i=0;i<r.size();i+=2) w+=r[i];
    return w;
}
Word low(int n) { return (Word{1}<<n)-1; }
Word binary(const Runs& r) {
    Word word=0;
    int shift=0;
    for (std::size_t i=0;i<r.size();++i) {
        if (!(i%2)) word|=low(r[i])<<shift;
        shift+=r[i];
    }
    return word;
}
int pop(Word word) { return __builtin_popcountll(word); }

// Direct recurrence using Wang's original LINEAR jumps, cutoff four, radius four.
using State=std::array<std::array<std::array<int,5>,5>,2>;
int linearVolume(const Runs& r) {
    State a{},b{};
    bool first=true;
    int site=1;
    for (int n : r) {
        for (int i=0;i<n;++i) {
            if (first) {
                a[0][0][site]=1;
                a[1][0][1-site]=1;
                first=false;
                continue;
            }
            for (int bit=0;bit<2;++bit) {
                int mismatch=(bit!=site);
                for (int j=0;j<5;++j) for (int d=0;d<5;++d) {
                    int previous=d-mismatch;
                    b[bit][j][d]=previous<0 ? 0 : a[bit][j][previous];
                    if (j && previous>=0) b[bit][j][d]+=a[1-bit][j-1][previous];
                }
            }
            a.swap(b);
        }
        site=1-site;
    }
    int result=0;
    for (const auto& bit : a) for (const auto& row : bit)
        result=std::accumulate(row.begin(),row.end(),result);
    return result;
}

// Independent count from every flip set of size at most four. Cache its cyclic
// edge mask by length. XOR against the center's edges gives all candidate edges.
Word cyclicEdges(Word x, int n) { return x^((x>>1)|((x&1)<<(n-1))); }
std::map<int,std::vector<Word>> maskCache;
const std::vector<Word>& flipEdges(int n) {
    auto [it,fresh]=maskCache.try_emplace(n);
    if (fresh) {
        auto& masks=it->second;
        auto visit=[&](auto& self,int next,int left,Word mask)->void {
            masks.push_back(cyclicEdges(mask,n));
            if (left) for (int i=next;i<n;++i) self(self,i+1,left-1,mask|(Word{1}<<i));
        };
        visit(visit,0,4,0);
    }
    return it->second;
}
int flipVolume(const Runs& r) {
    int n=length(r), result=0;
    Word marks=cyclicEdges(binary(r),n);
    for (Word edges : flipEdges(n)) result+=pop(marks^edges)<=4;
    return result;
}

// Return the orbit size of the lexicographically least dihedral representative,
// or zero for other profiles. Rotating one run may interchange the two bits.
int orbitSize(const Runs& r) {
    int m=static_cast<int>(r.size()), stabilizer=0;
    for (int start=0;start<m;++start) for (int step : {-1,1}) {
        int j=0;
        for (;j<m;++j) {
            int x=r[(start+j*step+m)%m];
            if (x<r[j]) return 0;
            if (x>r[j]) break;
        }
        if (j==m) ++stabilizer;
    }
    return (2*m)/stabilizer;
}

struct Totals {
    long long reps=0,ordered=0,excluded=0;
    int minGap=std::numeric_limits<int>::max(), maxOriginal=0;
};
std::map<std::pair<int,int>,int> sortedCache;
std::map<int,int> ternaryCache;

int sortedVolume(int w,int z) {
    auto [it,fresh]=sortedCache.try_emplace(std::minmax(w,z),0);
    if (fresh) {
        it->second=linearVolume({w,z});
        require(it->second==flipVolume({w,z}),"sorted independent count mismatch");
    }
    return it->second;
}
int tenRunAudit(Runs r) {
    // A possibly successful 4-flip mask with 8 exposed edges consists of four
    // nonadjacent singleton flips with at least seven old edges among the eight.
    // With six exposed edges it is three clusters each bounded by old edges,
    // so each cluster has length 1 or 2. Three successful flips have six old
    // exposed edges. These counts depend only on run lengths 1, 2, or >=3.
    // Compare this reduced-mask enumeration with the unreduced linear DP for
    // every finite base, regardless of the reduction argument.
    int key=0;
    for (int& x : r) { x=std::min(x,3); key=3*key+x-1; }
    auto [it,fresh]=ternaryCache.try_emplace(key,0);
    if (fresh) it->second=flipVolume(r);
    return it->second;
}
void record(Runs r,int orbit,Totals& out) {
    int n=length(r),m=static_cast<int>(r.size());
    if (n<=8) {
        auto free=std::find(r.begin(),r.end(),5);
        if (free==r.end()) { out.excluded+=orbit; return; }
        require(m==4 && n==8 && std::count(r.begin(),r.end(),5)==1,"unexpected sub-proper cell");
        ++*free; ++n;
    }
    int original=linearVolume(r);
    int other=m==10 ? tenRunAudit(r) : flipVolume(r);
    require(original==other,"independent center count mismatch");
    int w=ones(r);
    int gap=sortedVolume(w,n-w)-original;
    require(gap>=0,"negative sorting gap");
    ++out.reps;
    out.ordered+=orbit;
    out.minGap=std::min(out.minGap,gap);
    out.maxOriginal=std::max(out.maxOriginal,original);
}
void enumerate(Runs& r,int i,Totals& out) {
    if (i==static_cast<int>(r.size())) {
        int count=orbitSize(r);
        if (count) record(r,count,out);
        return;
    }
    for (int x=1;x<=5;++x) { r[i]=x; enumerate(r,i+1,out); }
}
void twelveRunBounds() {
    // Exactly four nonadjacent singleton runs can erase the eight required
    // distinct edges. Their indices are a subset of the independent 4-sets of C12.
    int independent=0, anchored=0;
    Word sorted=low(6), linearEdges=low(11);
    for (Word x=0;x<(Word{1}<<12);++x) {
        Word rotate=(x>>1)|((x&1)<<11);
        independent+=(pop(x)==4 && !(x&rotate));
        if ((x&(Word{1}<<2)) && !(x&(Word{1}<<9)) && pop(x^sorted)<=4 &&
                pop((x^(x>>1))&linearEdges)<=4) ++anchored;
    }
    require(independent==105 && anchored==171,"twelve-run bounds disagree");
    std::cout<<"12 runs: at most "<<independent<<", sorted at least "<<anchored<<'\n';
}
int main() {
    std::cout<<"runs dihedralCells orderedProperCells excludedImproper maximumOriginal minimumGap\n";
    for (int m : {4,6,8,10}) {
        Runs r(m);
        Totals out;
        enumerate(r,0,out);
        int expected=1;
        for (int i=0;i<m;++i) expected*=5;
        require(out.ordered+out.excluded==expected,"dihedral multiplicities missed a cell");
        std::cout<<m<<' '<<out.reps<<' '<<out.ordered<<' '<<out.excluded<<' '
                 <<out.maxOriginal<<' '<<out.minGap<<'\n'<<std::flush;
    }
    twelveRunBounds();
}
