// Fixed-weight Wang comparison, cutoff four. Count ordinary words directly.
// Adapted from gitfalconhub/wang-hamming-sorting bb31c89, checks/four_marked_runs.cpp.
// Here d=p+E-2, stable lengths begin at 6, and affine growth starts at width 4.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using I = std::int64_t;
using Row = std::array<I,6>;
using Index = std::array<int,10>;
constexpr int limit = 4;
void require(bool b) {
    if (!b) throw std::runtime_error("certificate invariant failed");
}
I choose(int n, int k) {
    I v = 1;
    for (int j=1; j<=k; ++j) v = v*(n-j+1)/j;
    return v;
}

// Count by changes, last bit and mismatch count. Slot zero for distances
// is a sentinel. The width W covers all distances through the radius.
template<int W>
Row volumes(const std::string& core, int d, int padding) {
    require(!core.empty() && d<W && padding>0 && core.size()+padding+5<=128);
    std::uint32_t a[5][2][W+1]{};
    for (int b=0; b<2; ++b) a[0][b][1+(core[0]-'0'!=b)]=1;
    auto step = [&](int x) {
        for (int r=4; r>0; --r) {
            auto *same=a[r][x], *opp=a[r][1-x];
            const auto *lo=a[r-1][1-x], *hi=a[r-1][x];
            for (int j=W; j>=1; --j) {
                same[j]+=lo[j];
                opp[j]=opp[j-1]+hi[j-1];
            }
        }
        for (int j=W; j>=1; --j) a[0][1-x][j]=a[0][1-x][j-1];
    };
    for (std::size_t i=1; i<core.size(); ++i) step(core[i]-'0');
    for (int i=0;i<padding-1;++i) step(0);
    Row v{};
    for (int i=0;i<6;++i) {
        step(0);
        for (auto& pair:a) for (auto& row:pair)
            for (int j=1;j<=d+1;++j) v[i]+=row[j];
    }
    return v;
}
Row balls(const std::string& B, int d, int M) {
    if (d<16) return volumes<16>(B,d,M);
    if (d<24) return volumes<24>(B,d,M);
    if (d<32) return volumes<32>(B,d,M);
    return volumes<64>(B,d,M);
}
Row gap(const std::string& B, int d, int M) {
    static std::map<std::array<int,3>,Row> grouped;
    int w=std::count(B.begin(),B.end(),'1'), n=int(B.size())+M;
    auto key=std::array<int,3>{w,n,d};
    auto it=grouped.find(key);
    if (it==grouped.end())
        it=grouped.emplace(key,balls(std::string(w,'1'),d,n-w)).first;
    Row g=it->second, v=balls(B,d,M);
    for (int j=0;j<6;++j) g[j]-=v[j];
    return g;
}
struct Point { std::string B; int mark, p, E; };
struct Domain {
    int s, pos;
    std::string colors;
    Index base{};
    Point build(const Index& x) const {
        Point y{"",-1,0,0};
        char last='0';
        int run=0, free_index=s+2;
        for (int i=0;i<s+2;++i) {
            char bit=i==s+1 ? '0' : colors[i];
            char opposite=last=='1' ? '0' : '1';
            for(int k=0;k<base[i]+x[i];++k) {
                y.B+=opposite;
                y.B+=last;
            }
            if (last==bit) y.B+=opposite;
            if (i==s+1) break;
            int len=1;
            if (i==pos) y.mark=int(y.B.size());
            else {
                len=base[s+2+run++];
                if (len==6) len+=x[free_index++];
                y.E+=len-1;
            }
            y.B.append(len,bit);
            last=bit;
        }
        int L=int(y.B.size());
        y.p=(L+1-y.E)/2;
        require(y.B.front()=='1' && y.B.back()=='1' && 2*y.p-1+y.E==L);
        require(y.mark>=0 && (y.mark==0 || y.B[y.mark-1]!=y.B[y.mark]) &&
                (y.mark==L-1 || y.B[y.mark+1]!=y.B[y.mark]));
        return y;
    }
};
// Coordinates for widths 0..4 and terminal slope. Missing widths use 0.
Row sample(const Point& y) {
    require(y.p>=3);
    int d=y.p+y.E-2, start=std::max(0,3-y.E);
    std::string next=y.B;
    next.insert(y.mark,1,y.B[y.mark]);
    auto before=gap(y.B,d,y.E-2+start);
    auto after=gap(next,d,y.E-2+start);
    Row result{};
    for (int i=start;i<6;++i) result[i]=after[i-start]-before[i-start];
    result[5]-=result[4];
    return result;
}

struct Grid {
    int dim;
    std::vector<Index> points;
    std::vector<std::pair<int,int>> ops;
    Grid(int gaps,int free):dim(gaps+free) {
        require(dim<=int(Index{}.size()));
        // Lower set: total degree <=3, plus pure gap monomials of degree 4.
        auto generate=[&](auto&& self,Index x,int i,int remaining)->void {
            if(i==dim) { points.push_back(x); return; }
            int bound=remaining;
            if(i==gaps) {
                if(!remaining) { points.push_back(x); return; }
                --bound;
            }
            for(int t=0;t<=bound;++t) {
                x[i]=t;
                self(self,x,i+1,bound-t);
            }
        };
        generate(generate,Index{},0,4);
        require(I(points.size())==choose(dim+3,3)+choose(gaps+3,4));
        std::map<Index,int> index;
        for(int j=0;j<int(points.size());++j) require(index.emplace(points[j],j).second);
        for(int i=0;i<dim;++i)
            for(int level=1;level<=4;++level)
                for(int j=int(points.size())-1;j>=0;--j) if(points[j][i]>=level) {
                    auto prev=points[j]; --prev[i];
                    int k=index.at(prev);
                    require(k<j);
                    ops.emplace_back(j,k);
                }
    }
};

struct Stats {
    I polynomials=0, positive=0, total=0, domains=0, checks=0;
    Row mins{};
    Stats() { mins.fill(1LL<<60); }
};
void verify(const Domain& D,const Grid& g,Stats& t,bool records) {
    int start=std::max(0,3-D.build({}).E);
    t.polynomials+=6-start;
    std::vector<Row> c;
    c.reserve(g.points.size());
    for(const auto& idx:g.points) c.push_back(sample(D.build(idx)));
    for(auto [j,k]:g.ops) for(int i=start;i<6;++i) c[j][i]-=c[k][i];
    Row predicted{};
    Index extra{};
    for(int k=0;k<g.dim;++k) extra[k]= k<D.s+2 ? 1+k%2 : 4+k%4;
    for(int j=0;j<int(c.size());++j) {
        I factor=1;
        for(int k=0;k<g.dim;++k) factor*=choose(extra[k],g.points[j][k]);
        for(int i=start;i<6;++i) {
            I x=c[j][i];
            if (x<0) {
                std::cerr<<"Negative coefficient at colors "<<D.colors<<" mark "<<D.pos<<" base";
                for(int z:D.base) std::cerr<<" "<<z;
                std::cerr<<" index";
                for(int z:g.points[j]) std::cerr<<" "<<z;
                std::cerr<<" coordinate "<<i<<" value "<<x<<'\n';
                throw std::runtime_error("sign test failed");
            }
            if(j==0) t.mins[i]=std::min(t.mins[i],x);
            ++t.total;
            t.positive+=(x>0);
            predicted[i]+=x*factor;
        }
    }
    auto y=D.build(extra);
    require(predicted==sample(y));
    t.checks+=6-start;
    if(records) {
        std::cout<<y.B<<' '<<y.mark;
        for(I x:predicted) std::cout<<' '<<x;
        std::cout<<'\n';
    }
}
void certify(int s,bool records) {
    Stats t;
    std::vector<Grid> grids;
    for(int h=0;h<=s;++h) grids.emplace_back(s+2,h);
    for(int pos=0;pos<=s/2;++pos) for(int mask=0;mask<(1<<(s+1));++mask) {
        Domain D{s,pos,"",{}};
        for(int i=0;i<=s;++i) D.colors+=char('0'+((mask>>i)&1));
        for(int i=0;i<s;++i) D.base[s+2+i]=2;
        int need=std::max(0,3-D.build({}).p);
        // Cover all sufficiently long skeletons by translating by each
        // distribution of the minimum required number of pairs.
        auto translate=[&](auto&& self,int i,int left)->void {
            if(i<s+2) {
                for(int k=0;k<=left;++k) {
                    D.base[i]=k;
                    self(self,i+1,left-k);
                }
            } else if(left==0) {
                ++t.domains;
                int variants=1;
                for(int j=0;j<s;++j) variants*=5;
                for(int code=0;code<variants;++code) {
                    int free=0, v=code;
                    for(int j=0;j<s;++j) {
                        int len=2+v%5; v/=5;
                        D.base[s+2+j]=len;
                        free+=(len==6);
                    }
                    verify(D,grids[free],t,records);
                }
            }
        };
        translate(translate,0,need);
    }
    const long long skip=1LL<<60;
    const long long minima[5][6]={{skip,skip,skip,2,2,0},{17,7,4,5,5,0},{11,6,13,16,18,0},
                                  {12,28,38,46,49,1},{38,66,88,104,119,2}};
    const long long coeffs[5]={225,10350,258104,3450432,86757120};
    require(t.checks==t.polynomials && t.total==coeffs[s]);
    for(int j=0;j<6;++j)require(t.mins[j]==minima[s][j]);
    std::cerr<<"long runs "<<s<<" domains "<<t.domains<<" polynomials "<<t.polynomials
             <<" coefficients "<<t.total<<" positive "<<t.positive<<" extrapolations "<<t.checks
             <<" minima";
    for (int j=0;j<6;++j) {
        if(t.mins[j]==(1LL<<60)) std::cerr<<" -";
        else std::cerr<<" "<<t.mins[j];
    }
    std::cerr<<'\n';
}
} // namespace
int main(int argc,char** argv) {
    bool records=argc==2 && std::string(argv[1])=="--records";
    require(argc==1 || records);
    for(int s=0;s<=limit;++s) certify(s,records);
}
