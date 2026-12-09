// c++ -std=c++17 -O3 checks/capped_radii.cpp -o /tmp/capped-radii && /tmp/capped-radii
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::vector<int>;
using Count = std::uint64_t;

void require(bool condition, const char *message) {
    if (!condition) throw std::runtime_error(message);
}

// Track the candidate's last bit, its ordinary linear changes, and Hamming distance.
Count linear_volume(const Word &center, int d) {
    using State = std::array<std::array<std::array<Count, 6>, 2>, 5>;
    State a{}, b{};
    for (int bit = 0; bit <= 1; ++bit) a[0][bit][bit != center.front()] = 1;
    for (std::size_t i = 1; i < center.size(); ++i) {
        b = {};
        for (int k = 0; k <= 4; ++k) {
            for (int bit = 0; bit <= 1; ++bit) {
                int miss = (center[i] != bit);
                for (int j = 0; j + miss <= d; ++j)
                    b[k][bit][j+miss] = a[k][bit][j] + (k ? a[k-1][1-bit][j] : 0);
            }
        }
        a.swap(b);
    }
    Count result = 0;
    for (const auto &by_bit : a)
        for (const auto &by_distance : by_bit)
            result += std::accumulate(by_distance.begin(), by_distance.begin()+d+1, Count(0));
    return result;
}

// Independent replay: two phases per set of zero, two, or four distinct circular cuts.
Count boundary_volume(const Word &center, int d) {
    const int n = static_cast<int>(center.size());
    std::vector<int> prefix(n+1);
    for (int i = 0; i < n; ++i) prefix[i+1] = prefix[i] + (center[i] ? -1 : 1);
    const int weight = std::accumulate(center.begin(),center.end(),0);
    auto phases = [&](int increment) {
        int distance = weight + increment;
        return int(distance <= d) + int(n-distance <= d);
    };
    Count result = phases(0);
    for (int a=0; a<n; ++a) for (int b=a+1; b<n; ++b) {
        int first = prefix[b]-prefix[a];
        result += phases(first);
        for (int c=b+1; c<n; ++c) for (int e=c+1; e<n; ++e)
            result += phases(first + prefix[e]-prefix[c]);
    }
    return result;
}

struct Stats {
    Count all = 0, proper = 0, reps = 0, midpoint = 0, ties = 0, replayed = 0;
    Count ordinary_hash = 0, sorted_hash = 0;
    int min_gap = std::numeric_limits<int>::max();
    int min_above = std::numeric_limits<int>::max();
};

struct Certificate {
    int d, m, cap;
    Word a;
    Stats stats;
    std::map<std::pair<int,int>, Count> sorted_cache;
    std::vector<std::pair<unsigned,unsigned>> records;
    Certificate(int radius, int runs, bool save_records) :
        d(radius), m(runs), cap(std::max(1,d-2)), a(m+1,1) {
        if (save_records) {
            std::size_t size=1;
            for (int i=0; i<m; ++i) size*=3;
            records.resize(size);
        }
    }

    // The input is the lexicographically least rotation. Its least period is p.
    void necklace(int p) {
        bool reflection_in_orbit = false;
        for (int start = 0; start < p; ++start) {
            int cmp = 0;
            for (int j = 0; j < m && cmp == 0; ++j)
                cmp = a[1+(start-j+m)%m] - a[1+j];
            if (cmp < 0) return;
            if (cmp == 0) reflection_in_orbit = true;
        }
        int orbit = reflection_in_orbit ? p : 2*p;
        stats.all += orbit;
        int n = std::accumulate(a.begin()+1,a.end(),0);
        if (n <= 2*d) return;
        ++stats.reps;
        stats.proper += orbit;
        Word center;
        for (int j=0; j<m; ++j) center.insert(center.end(),a[1+j],j%2);
        int w = std::accumulate(center.begin(),center.end(),0);
        auto key = std::make_pair(n, std::min(w,n-w));
        auto it = sorted_cache.find(key);
        if (it == sorted_cache.end()) {
            Word sorted(n);
            std::fill(sorted.begin(),sorted.begin()+key.second,1);
            Count value = linear_volume(sorted,d);
            require(value==boundary_volume(sorted,d),"sorted replay mismatch");
            it = sorted_cache.emplace(key,value).first;
        }
        Count value = linear_volume(center,d), sorted_value = it->second;
        if (n<=12 || stats.reps==1 || stats.reps%251==0) {
            require(value==boundary_volume(center,d),"ordinary replay mismatch");
            ++stats.replayed;
        }
        require(sorted_value>=value,"negative sorting gap");
        int gap = static_cast<int>(sorted_value-value);
        stats.min_gap=std::min(stats.min_gap,gap);
        if (n==2*d+1) {
            require(gap==0,"midpoint was not a tie");
            ++stats.midpoint;
        } else {
            stats.min_above=std::min(stats.min_above,gap);
        }
        if (gap==0) ++stats.ties;
        // Additive cross-checks against an independent all-ordered-profiles enumeration.
        for (int direction : {1,-1}) {
            if (direction==-1 && reflection_in_orbit) break;
            for (int start=0; start<p; ++start) {
                Count code = 0;
                for (int j=0; j<m; ++j) code=3*code+a[1+(start+direction*j+m)%m]-1;
                if (!records.empty()) {
                    require(records[code].second==0,"duplicate expanded orbit member");
                    records[code]={static_cast<unsigned>(value),static_cast<unsigned>(sorted_value)};
                }
                stats.ordinary_hash += (code+1)*(value+1);
                stats.sorted_hash += (code+1)*(sorted_value+1);
            }
        }
    }

    // Generate each necklace once. At position t, keep the period or begin a new period.
    void generate(int t, int p) {
        if (t>m) {
            if (m%p==0) necklace(p);
            return;
        }
        a[t]=a[t-p];
        generate(t+1,p);
        for (int v=a[t-p]+1; v<=cap; ++v) {
            a[t]=v;
            generate(t+1,t);
        }
    }

    Stats run() {
        generate(1,1);
        // Count ordered compositions independently by length, including the proper fence.
        std::vector<Count> ways(m*cap+1); ways[0]=1;
        for (int i=0;i<m;++i) {
            std::vector<Count> next(ways.size());
            for (int n=0;n<=i*cap;++n)
                for (int v=1;v<=cap;++v) next[n+v]+=ways[n];
            ways.swap(next);
        }
        require(stats.all==std::accumulate(ways.begin(),ways.end(),Count(0)),"incomplete orbit cover");
        Count proper=0;
        for (int n=2*d+1; n<=m*cap; ++n) proper+=ways[n];
        require(stats.proper==proper,"incomplete proper orbit cover");
        return stats;
    }
};

int main(int argc, char **argv) {
    bool records = argc==2 && std::string(argv[1])=="--records";
    if (argc!=1 && !records) return 2;
    std::ios::sync_with_stdio(false);
    if (!records)
        std::cout<<"d m proper_ordered reps midpoint_reps tie_reps min_gap min_above_midpoint replayed ordinary_checksum sorted_checksum\n";
    for (int d : {3,4,5}) {
        if (records && d!=5) continue;
        for (int m=2; m<=4+2*d; m+=2) {
            Certificate certificate(d,m,records);
            auto s=certificate.run();
            if (records) {
                for (std::size_t code=0; code<certificate.records.size(); ++code) {
                    auto [actual, sorted]=certificate.records[code];
                    if (sorted) std::cout<<m<<" "<<code<<" "<<actual<<" "<<sorted<<"\n";
                }
                continue;
            }
            auto show=[](int x) { return x==std::numeric_limits<int>::max() ? -1 : x; };
            std::cout<<d<<" "<<m<<" "<<s.proper<<" "<<s.reps<<" "<<s.midpoint<<" "<<s.ties<<" "
                     <<show(s.min_gap)<<" "<<show(s.min_above)<<" "<<s.replayed<<" "
                     <<s.ordinary_hash<<" "<<s.sorted_hash<<"\n";
        }
    }
}
