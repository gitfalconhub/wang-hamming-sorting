// Verify the Newton coefficients of the same-weight cutoff-four sorting gap.
// c++ -std=c++17 -O2 -Wall -Wextra -pedantic checks/run_differences.cpp -o /tmp/wang-newton
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

using Count = std::int64_t;
using Runs = std::vector<int>;
struct Counts { Count cutoffFour, lowerCutoffSum; };
struct Volumes { Count original, sorted, lowerCutoffGap; Count gap() const { return sorted-original; } };

template<int D> Counts volume(const Runs& runs) {
    // Last candidate bit, number of adjacent changes, and Hamming distance.
    using States = std::array<std::array<std::array<Count,D+1>,5>,2>;
    States states{}, next{};
    bool first = true;
    int target = 1;
    for (int length : runs) {
        for (int p = 0; p < length; ++p) {
            if (first) {
                for (int b = 0; b < 2; ++b) states[b][0][b!=target] = 1;
                first = false;
                continue;
            }
            for (int b = 0; b < 2; ++b) {
                int mismatch = b!=target;
                for (int j = 0; j <= 4; ++j) for (int e = 0; e <= D; ++e) {
                    next[b][j][e] = e < mismatch ? 0 : states[b][j][e-mismatch];
                    if (j && e >= mismatch) next[b][j][e] += states[1-b][j-1][e-mismatch];
                }
            }
            states.swap(next);
        }
        target = 1-target;
    }
    Count result = 0;
    for (const auto& bit : states) for (const auto& row : bit)
        result = std::accumulate(row.begin(),row.end(),result);
    // A word at distance e<D contributes to V_2(y,j) for D-e values j<D.
    Count lower=0;
    for (const auto& bit : states) for (int j=0; j<=2; ++j)
        for (int e=0; e<D; ++e) lower+=(D-e)*bit[j][e];
    return {result,lower};
}

bool canonical(const Runs& x) {
    // Moving the seam, reversing, and interchanging both bits preserve even-cutoff gaps.
    int m = static_cast<int>(x.size());
    for (int start = 0; start < m; ++start) for (int step : {-1,1}) {
        for (int j = 0; j < m; ++j) {
            int other = x[(start+step*j+m)%m];
            if (other < x[j]) return false;
            if (other > x[j]) break;
        }
    }
    return true;
}

struct Statistics {
    Count bases=0, slopes=0, seconds=0, positiveSeconds=0, replays=0;
    Count minGap=std::numeric_limits<Count>::max(), minSlope=std::numeric_limits<Count>::max();
};

template<int D> class Check {
    int m;
    std::vector<int> alphabet;
    std::map<std::pair<int,int>,Counts> sortedCache;
    Statistics stats;

    Volumes volumes(const Runs& x) {
        int color[2]{};
        for (int i = 0; i < m; ++i) color[i%2] += x[i];
        std::pair<int,int> key=std::minmax(color[0],color[1]);
        auto [it,inserted]=sortedCache.try_emplace(key,Counts{0,0});
        if (inserted) it->second=volume<D>({key.first,key.second});
        Counts original=volume<D>(x);
        return {original.cutoffFour,it->second.cutoffFour,it->second.lowerCutoffSum-original.lowerCutoffSum};
    }

    void checkBase(const Runs& base, const Runs& free) {
        ++stats.bases;
        Volumes v=volumes(base);
        stats.minGap=std::min(stats.minGap,v.gap());
        assert(v.gap()>=0);
        std::vector<Volumes> unit;
        for (int i : free) {
            Runs point=base;
            ++point[i];
            Volumes u=volumes(point);
            unit.push_back(u);
            Count slope=u.gap()-v.gap();
            ++stats.slopes;
            stats.minSlope=std::min(stats.minSlope,slope);
            assert(slope==v.lowerCutoffGap && slope>=0);
        }
        for (std::size_t a=0; a<free.size(); ++a) for (std::size_t b=a; b<free.size(); ++b) {
            int i=free[a], j=free[b];
            Runs point=base;
            ++point[i]; ++point[j];
            Volumes pair=volumes(point);
            Count old=pair.original-unit[a].original-unit[b].original+v.original;
            Count sorted=pair.sorted-unit[a].sorted-unit[b].sorted+v.sorted;
            int opposite=0;
            for (int pos=(1-i%2); pos<m; pos+=2) opposite+=base[pos];
            int budget=D-opposite;
            Count expected=(i%2==j%2 && budget>=2) ? budget*(budget-1)/2 : 0;
            assert(old==expected && sorted==expected);
            ++stats.seconds;
            if (expected>0) ++stats.positiveSeconds;
        }
        if (!free.empty()) {
            Runs point=base;
            Count predicted=v.gap();
            for (std::size_t a=0; a<free.size(); ++a) {
                int h=1+static_cast<int>(a%3);
                point[free[a]]+=h;
                predicted+=h*(unit[a].gap()-v.gap());
            }
            assert(predicted==volumes(point).gap());
            ++stats.replays;
        }
    }

    void enumerate(Runs& base,int at) {
        if (at<m) {
            for (int length : alphabet) { base[at]=length; enumerate(base,at+1); }
            return;
        }
        if (!canonical(base)) return;
        Runs free;
        for (int i=0; i<m; ++i) if (base[i]==D+1) free.push_back(i);
        int n=std::accumulate(base.begin(),base.end(),0);
        if (n>2*D) { checkBase(base,free); return; }
        if (free.empty()) return;
        // The only sub-proper cell with any free coordinate is D=6, m=6,
        // with lengths 7,1,1,1,1,1. Its proper part starts at the next length.
        assert(free.size()==1);
        Runs proper=base;
        proper[free.front()]+=2*D+1-n;
        checkBase(proper,free);
    }
public:
    explicit Check(int runs) : m(runs) {
        int maxShort=(m==6 || D<=4) ? D : 3;
        for (int j=1; j<=maxShort; ++j) alphabet.push_back(j);
        alphabet.push_back(D+1);
    }
    void run() {
        Runs base(m);
        enumerate(base,0);
        std::cout << D << ' ' << m << ' ' << stats.bases << ' ' << stats.minGap << ' '
                  << stats.slopes << ' ' << stats.minSlope << ' ' << stats.seconds << ' '
                  << stats.positiveSeconds << ' ' << stats.replays << '\n' << std::flush;
    }
};

int main() {
    std::cout << "d runs bases minGap slopes minSlope seconds positiveOnBothSides higherExtensionChecks\n";
    // An explicit nonzero quadratic term on each side cancels in the gap.
    for (int h=0; h<=2; ++h) {
        Counts old=volume<6>({7+h,1,7,1,7,1});
        Counts ref=volume<6>({21+h,3});
        const Count observed[3][2]={{1897,2477},{2016,2648},{2138,2822}};
        assert(old.cutoffFour==observed[h][0] && ref.cutoffFour==observed[h][1]);
        assert(ref.lowerCutoffSum-old.lowerCutoffSum==52);
    }
    Check<3>(6).run(); Check<3>(8).run();
    Check<4>(6).run(); Check<4>(8).run();
    Check<5>(6).run(); Check<5>(8).run();
    Check<6>(6).run(); Check<6>(8).run();
}
