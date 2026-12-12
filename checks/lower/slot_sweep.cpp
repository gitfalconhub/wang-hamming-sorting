// One through four alternating blocks at d=p+E-2. Exact Newton coefficients for low degrees.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
#include <stdexcept>
using namespace std;
using I=int64_t;
#ifdef NDEBUG
#error "Certificate requires assertions"
#endif
using P=__uint128_t;
using Row=array<I,6>;
// Orders of length 3 or 4 use the reduced gain. The last coordinate
// of Row is zero in this case and is omitted from printed predictions.
static string order;
static bool full;
static int threshold;
static int initial_p;
struct State{
    // slot [rank][last bit], digits for 0..4 losses
    P a[5][2]={{1,1},{0,0},{0,0},{0,0}};
    I empty=1,ones=1,ten=0,t=0;
    void extra(int c){
        for(int r=4;r>=0;--r){
            auto l=a[r][0]+(r?a[r-1][1]<<24:0);
            auto h=a[r][1]+(r?a[r-1][0]:0);
            a[r][0]=c?l:l<<24;
            a[r][1]=c?h<<24:h;
        }
        if(c){t+=ten; ones+=empty;}else ten+=ones;
    }
    void pair01(bool active){
        for(int r=4;r>=0;--r)for(int b=0;b<=1;++b){
            P v=active?0:a[r][b];
            if(r)v+=16777217*a[r-1][1-b];
            if(r>=2)v+=a[r-2][b]<<(48*b);
            a[r][b]=v;
        }
        I nt=ten+ones, nten=ones, no=empty;
        if(active){empty=0;ones=0;ten=0;t=0;}
        t+=nt; ten+=nten; ones+=no;
    }
    int get(int r,int b,int loss)const{
        return (loss<0||loss>4)?0:int((a[r][b]>>(24*loss))&16777215);
    }
    int odd(int r,int loss)const{return get(r,0,loss)+get(r,1,loss);}
};
struct Domain{
    string colors; int mark,k;
    int n=0,idx=-1,crit=0;
    int color[8]{},need[9]{},act[9]{},len[8]{},freeidx[8]{};
    Row eval()const{
        State old,cur;
        int N=0,L=0;
        for(int j=0;j<=n;++j){
            for(int h=0;h<act[j];++h){old.pair01(true);cur.pair01(true);}
            if(need[j]){old.pair01(false);cur.pair01(false);}
            if(j==n)break;
            N+=len[j]; if(!color[j])L+=len[j];
            for(int h=0;h<len[j];++h){
                if(j!=idx)old.extra(color[j]);
                cur.extra(color[j]);
            }
        }
        assert(N>=6&&N<=57&&len[idx]==1);
        int U=cur.get(2,0,1), V=cur.get(2,0,2), W=cur.get(2,0,3);
        int u=old.get(2,0,0), v=old.get(2,0,1), w=old.get(2,0,2);
        int Y4=cur.odd(3,0),Y3=cur.odd(3,1),Y2=cur.odd(3,2);
        int X3=old.odd(3,0),X2=old.odd(3,1);
        int D=cur.odd(1,1),d=old.odd(1,0);
        Row r{};
        int f=0;
        for(int m=0;m<6;++m){
            f+=cur.get(4,0,4-m);
            if(m)f-=old.get(4,0,4-m);
            int M=N-3+m;
            int I1=(m>=1),I2=(m>=2),I3=(m>=3);
            int cost=M*W+(M+2+I1*M)*V+(M+3+I1*(M+2)+I2*M)*U
                 -I1*M*w-(I1*(M+2)+I2*M)*v-(I1*(M+3)+I2*(M+2)+I3*M)*u;
            cost+=(M+4+I1*(M+3)+I2*(M+2)+I3*M)*cur.get(2,0,0);
            int R=Y2+(1+I1)*Y3+(1+I1+I2)*Y4-I1*X2-(I1+I2)*X3;
            // Apply the forward difference of the net grouped charge.
            auto charge=[&](int p){
                auto zero=[&](int z){return M*z+z*(z-1)/2;};
                if(L>2)return 0;
                if(L==2)return (!color[idx]&&I1)?M+p:zero(p+1);
                if(!L){
                    int P=M+p-1,w=p+N;
                    auto c2=[](int s){return (s+3)*(3*s+4)/2;};
                    return c2(P)+2*P-(P+2)*(w-2)-P*(w-3)+(w-3)*(w-4)/2-c2(M)-I1*P;
                }
                assert(L==1 && colors[0]=='1');
                int due=(M+p)*(m+2)-M*(M+2)+I1*zero(p);
                if(color[idx])return due-I1*zero(p);
                return due-I1*((M+p-1)*(m+1)-M*(M+2))-I2*zero(p-1);
            };
            int p=initial_p;
            int grouped=k==0?charge(p):k==1?charge(p+1)-charge(p):charge(p+2)-2*charge(p+1)+charge(p);
            r[m]=(full?f:0)+4*cur.t+4*m*(cur.t-old.t)-cost-R-grouped+M*(D-I1*d)+cur.get(2,1,0)+(2*M+3+I1*M)*cur.odd(1,0);
        }
        r[5]-=r[4];
        if(!full){
            assert(r[4]-r[3]==r[5]);
            r[4]=r[5];r[5]=0;
        }
        return r;
    }
};
struct Stats{
    I shapes=0,domains=0,points=0,issues=0;
    Row minall={999999,999999,999999,999999,999999,999999};
    Row origins=minall;
    I grouped=0;
    int best=1000000;
};
static void writeword(const Domain& d,ostream& o){
    for(int j=0;j<=d.n;++j){
        o<<string(d.act[j],'+')<<string(d.need[j],'/');
        if(j!=d.n){
            if(j==d.idx)o<<"*";
            o<<string(d.len[j],"01"[d.color[j]]);
        }
    }
}
static void extrapolate(Domain d,bool mixed){
    // Reconstruct a test point using only the prescribed interpolation nodes.
    int target[8]{};
    for(int j=0;j<d.n;j++){
        bool fixed=j==d.idx || (mixed && !d.color[j]);
        d.len[j]=fixed?1:threshold;
        target[j]=fixed?0:1+(j%3);
    }
    Row answer{};
    int selected[3]{};
    auto add=[&](auto&& self,int l,int low,I factor)->void{
        for(int mask=0;mask<(1<<l);++mask){
            int sign=1;
            for(int h=0;h<l;++h)if(mask&(1<<h))++d.len[selected[h]];else sign=-sign;
            auto a=d.eval();
            for(int h=0;h<l;++h)if(mask&(1<<h))--d.len[selected[h]];
            for(int h=0;h<6;++h)answer[h]+=sign*factor*a[h];
        }
        if(l==3-d.k)return;
        for(int j=low;j<d.n;++j){
            int seen=int(count(selected,selected+l,j));
            if(target[j]<=seen)continue;
            selected[l]=j;
            self(self,l+1,j,factor*(target[j]-seen)/(seen+1));
        }
    };
    add(add,0,0,1);
    for(int j=0;j<d.n;++j)d.len[j]+=target[j];
    assert(answer==d.eval());
    writeword(d,cout);
    for(int j=0;j<(full?6:5);++j)cout<<" "<<answer[j];
    cout<<"\n";
}
void test(Domain& d,Stats& st,int free){
    ++st.domains;
    auto r=d.eval();
    if(d.k==0&&r[0]<st.best){
        st.best=int(r[0]);cerr<<"width-zero record "<<st.best<<" ";writeword(d,cerr);cerr<<endl;
    }
    if(d.crit)for(int i=0;i<4;++i)r[i]-=2;
    for(int i=0;i<6;i++)st.origins[i]=min(st.origins[i],r[i]);
    int L=0;for(int j=0;j<d.n;++j)if(!d.color[j])L+=d.len[j];
    if(L<=2)++st.grouped;
    auto check=[&](const Row& coeff,int degree){
        ++st.points;
        for(int i=0;i<6;++i)st.minall[i]=min(st.minall[i],coeff[i]);
        if(*min_element(coeff.begin(),coeff.end())<0){
            if(st.issues++<5){
                cerr<<"negative: k "<<d.k<<" colors "<<d.colors<<" mark "<<d.mark<<" seq ";
                for(int j=0;j<=d.n;j++){
                    cerr<<string(d.act[j],'+')<<string(d.need[j],'/');
                    if(j!=d.n)cerr<<string(d.len[j],"01"[d.color[j]]);
                }
                cerr<<" critical "<<d.crit<<" deg "<<degree<<" coeff";for(I x:coeff)cerr<<" "<<x;cerr<<endl;
            }
        }
    };
    check(r,0);
    int which[3]{};
    auto generate=[&](auto&& self,int start,int dep)->void{
        if(dep==3-d.k)return;
        for(int j=start;j<free;++j){
            which[dep]=d.freeidx[j];
            int z=dep+1;
            Row delta{};
            for(int mask=0;mask<(1<<z);++mask){
                int sign=1;
                for(int u=0;u<z;++u)if(mask&(1<<u))++d.len[which[u]];else sign=-sign;
                auto val=mask?d.eval():r;
                if(mask&&d.crit)for(int i=0;i<4;++i)val[i]-=2;
                for(int u=0;u<z;++u)if(mask&(1<<u))--d.len[which[u]];
                for(int i=0;i<6;++i)delta[i]+=sign*val[i];
            }
            check(delta,z);
            self(self,j,z);
        }
    };
    generate(generate,0,0);
}
void lengths(Domain& d,Stats& st,int j=0,int free=0){
    if(j==d.n){test(d,st,free);return;}
    if(j==d.idx){d.len[j]=1;lengths(d,st,j+1,free);return;}
    for(int t=1;t<=threshold;++t){
        d.len[j]=t;
        if(t==threshold)d.freeidx[free]=j;
        lengths(d,st,j+1,free+(t==threshold));
    }
}
void positions(Domain& d,Stats& st,int start,int remaining){
    if(!remaining){
        assert(count(d.need,d.need+d.n+1,1)==initial_p-1);
        int active=0;
        for(int i=0;i<=d.n;++i)active+=d.act[i];
        assert(active==d.k);
        // Reserve two units in each of the first four coordinates.
        d.crit=(order.size()==3&&d.k==2);
        if(order.size()==4 && d.k==2){
            int ix=0, active_at[3]={};
            for(int j=1;j<d.n;j++)if(d.color[j-1]!=d.color[j]){
                assert(ix<3); active_at[ix++]=d.act[j];
            }
            assert(ix==3);
            d.crit=(active_at[1]==1 && active_at[0]+active_at[2]==1);
        }
        extrapolate(d,false);extrapolate(d,true);
        ++st.shapes;lengths(d,st);return;
    }
    for(int i=start;i<=d.n;++i){++d.act[i];positions(d,st,i,remaining-1);--d.act[i];}
}
void split(Domain& d,Stats& st,int j,int left){
    if(j==6){
        d.need[d.n]=(d.colors.back()=='0');
        positions(d,st,0,left);
        d.need[d.n]=0;
        return;
    }
    int prev=d.n;
    for(int h=0;h<=(j==d.mark?0:left);++h){
        d.n=prev;
        if(j==d.mark)d.idx=prev;
        for(int k=0;k<=h;++k){
            int u=d.n++;
            d.color[u]=d.colors[j]-'0';
            d.act[u]=(k>0);
            d.need[u]=(!k&&j&&(d.colors[j-1]==d.colors[j]||d.colors[j]=='1'));
        }
        split(d,st,j+1,left-h);
        for(int u=prev;u<d.n;++u){d.act[u]=0;d.need[u]=0;}
    }
    d.n=prev;
}
struct Expected {
    string pattern;
    int base,choices;
    Row minima[3];
};
int main(int argc,char** argv){
    const Expected cases[]={
        {"1010",5,10,{{108,140,160,180,6,0},{46,52,54,55,0,0},{3,3,3,3,0,0}}},
        {"101",5,10,{{87,130,151,168,9,0},{40,47,49,50,0,0},{3,3,3,3,0,0}}},
        {"010",6,10,{{160,196,218,235,9,0},{52,57,59,60,0,0},{1,1,1,1,0,0}}},
        {"10",6,5,{{547,574,566,566,571,5},{184,184,185,181,181,0},{29,29,29,29,29,0}}},
        {"1",6,1,{{600,652,668,668,672,7},{246,250,236,225,221,0},{29,29,29,29,29,0}}},
        {"0",7,1,{{664,657,646,644,652,12},{225,231,230,223,225,0},{33,33,33,33,33,0}}}
    };
    if(argc!=2)return 1;
    order=argv[1];
    for(const auto& entry:cases)if(order==entry.pattern){
        full=order.size()<=2;
        threshold=full?5:4;
        initial_p=entry.base;
        for(int k=0;k<=2;++k){
            Stats st;
            for(int mask=0;mask<64;mask++){
                string colors,pattern;
                for(int j=0;j<6;++j){
                    char c="01"[(mask>>j)&1];
                    colors+=c;
                    if(pattern.empty()||pattern.back()!=c)pattern+=c;
                }
                if(pattern!=order)continue;
                for(int mark=0;mark<6;++mark){
                    Domain d{colors,mark,k};split(d,st,0,k);
                }
            }
            cerr<<"order "<<order<<" k "<<k<<" shapes "<<st.shapes<<" domains "<<st.domains
                <<" coefficients "<<st.points<<" negatives "<<st.issues<<" minima";
            for(int j=0;j<(full?6:5);++j)cerr<<" "<<st.origins[j];
            cerr<<endl;
            const I shapes[3]={6,72,498};
            const I points[2][3]={{41664,784128,6899712},{99000,2321250,26175000}};
            const I domains[2][3]={{6144,165888,2629632},{18750,600000,11306250}};
            if(st.issues || st.origins!=entry.minima[k] || st.shapes!=shapes[k]*entry.choices ||
               st.points!=points[full][k]*entry.choices || st.domains!=domains[full][k]*entry.choices)return 1;
        }
        return 0;
    }
    return 1;
}
