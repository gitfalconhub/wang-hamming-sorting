// Independent check for doubled core runs of colors 1*0*1*. Build with C++17.
#ifdef NDEBUG
#error "Run this check with assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Z=int64_t;
using Five=array<Z,5>;
using Rows=array<Five,6>;
using Key=array<int,3>;
static map<Key,Five> sorted_balls;
static clock_t start;

// Direct linear-word recurrence. State is last candidate bit, number of
// adjacent changes, and distance already spent. Keep only distances <=d.
static Five actual(const string& B,int d,int M) {
    assert(d<80 && B.size()+M+4<165);
    uint32_t a[2][5][81]={};
    a[1][0][1]=1;
    a[0][0][2]=1;
    Five answer{};
    for(int k=1;k<int(B.size())+M+4;k++){
        int b=(k<int(B.size())&&B[k]=='1');
        for(int r=4;r>=1;r--){
            for(int t=d+1;t>0;t--){
                a[b][r][t]+=a[1-b][r-1][t];
                a[1-b][r][t]=a[1-b][r][t-1]+a[b][r-1][t-1];
            }
        }
        for(int t=d+1;t>0;t--)a[1-b][0][t]=a[1-b][0][t-1];
        int m=k+1-int(B.size())-M;
        if(m>=0)for(auto& by_rank:a)for(auto& by_dist:by_rank)
            for(int j=1;j<=d+1;j++)answer[m]+=by_dist[j];
    }
    return answer;
}

// Independent signed calculation. Insert cuts in increasing order.
// The state counts complete prefixes with constant remaining suffix.
// Flipping that suffix adds its signed imbalance to the distance.
static Rows ledger(const string& B,int d,int M,int delta) {
    int L=B.size(), w=count(B.begin(),B.end(),'1'), z=L-w;
    assert(L<110 && L+M==2*d+1+delta);
    uint32_t a[2][5][111]={};
    a[0][0][w]=1;
    a[1][0][z]=1;
    int imbalance=z-w, left=0;
    Z T=0;
    for(int i=0;i<L;i++){
        if(B[i]=='1'){++left;++imbalance;}
        else{T+=left*(w-left);--imbalance;}
        if(i+1==L)break;
        for(int r=4;r>=1;r--)for(int b=0;b<=1;b++){
            int change=(b^((r-1)&1))?-imbalance:imbalance;
            for(int j=max(0,-change);j<=L-max(0,change);j++)
                a[b][r][j+change]+=a[b][r-1][j];
        }
    }
    Rows terms{};
    for(int m=0;m<=4;m++){
        Z P=M+m, S=P+z;
        int h=m+delta, I=h>=1,J=h>=2,K=h>=3;
        auto r=[&](int rank,int j)->Z{
            return Z(a[0][rank][d+j])+((rank&1)?a[1][rank][d+j]:0);
        };
        terms[0][m]=4*h*T;
        terms[1][m]=I*P*r(1,2);
        terms[2][m]=-I*P*r(2,1)-(J*P+I*(P+2))*r(2,2)
                   -(K*P+J*(P+2)+I*(P+3))*r(2,3);
        terms[3][m]=-I*r(3,2)-(I+J)*r(3,3);
        for(int j=1;j<=h;j++)terms[4][m]+=r(4,j);
        if(w==d+1)terms[5][m]=I*(P*(P-1)-S*(S-1))/2;
        if(w==d+2)terms[5][m]=I*(P*(P+2)-S*(S+4-w))+J*(P*(P-1)-S*(S-1))/2;
        assert(w<=d+2);
    }
    Key key={w,d,delta};
    if(!sorted_balls.count(key))sorted_balls[key]=actual(string(w,'1'),d,L+M-w);
    Five v=actual(B,d,M), s=sorted_balls.at(key);
    for(int m=0;m<=4;m++){
        Z h=0; for(auto& t:terms)h+=t[m];
        assert(h==s[m]-v[m]);
    }
    return terms;
}

struct Witness{
    Z value=(1LL<<60);
    string core; int mark=0,d=0,m=0;
    array<Z,8> split{};
};
struct Stats{
    Z profiles=0,marks=0;
    array<Z,5> kinds{};
    array<Witness,4> minima{};
    array<Witness,4> first{};
    void report(string label) const{
        cout<<label<<" profiles "<<profiles<<" marks "<<marks<<" grouped cases";
        for(Z v:kinds)cout<<' '<<v;
        cout<<'\n';
        for(int i=0;i<4;i++){
            auto write=[&](const Witness& t){
                cout<<t.value<<" old="<<t.core<<" index="<<t.mark<<" d="<<t.d<<" m="<<t.m<<" rows";
                for(auto a:t.split)cout<<' '<<a;
            };
            cout<<i<<" min ";write(minima[i]);if(first[i].value<0){cout<<" first negative ";write(first[i]);}
            cout<<'\n';
        }
        cout.flush();
    }
};
static void check(const vector<int>& runs,Stats& stats) {
    if(find(runs.begin(),runs.end(),2)==runs.end())return;
    int p=(runs.size()+1)/2,N=0,nonunit=0,stage=0;
    string B;
    for(int k=0;k<int(runs.size());k++){
        B.append(runs[k],(k&1)?'0':'1');
        N+=runs[k]-1;
        if(runs[k]>1){
            nonunit++;
            if(k&1){assert(stage<2);stage=1;}
            else if(stage)stage=2;
        }
    }
    assert(nonunit>=6 && N>=6);
    int d=p+N-2,M=N-1;
    auto after=ledger(B,d,M,1);
    stats.profiles++;
    int w=count(B.begin(),B.end(),'1');
    int mark=0;
    for(int len:runs){
        if(len==2){
            string old=B;old.erase(mark,1);
            auto before=ledger(old,d,M,0);
            int kind=w<=d?0:w==d+1?1+(B[mark]=='1'):3+(B[mark]=='1');
            stats.marks++; stats.kinds[kind]++;
            for(int m=0;m<=4;m++){
                array<Z,8> a{};
                for(int j=0;j<6;j++)a[j]=after[j][m]-before[j][m];
                a[6]=after[3][m]; a[7]=-before[3][m];
                assert(a[1]>=0 && a[4]>=0 && a[7]>=0);
                Z full=0; for(int j=0;j<6;j++)full+=a[j];
                array<Z,4> margins={full,full-a[4],full-a[4]-a[1],full-a[4]-a[1]-a[7]};
                for(int j=0;j<4;j++){
                    if(margins[j]<stats.minima[j].value)stats.minima[j]={margins[j],old,mark,d,m,a};
                    if(margins[j]<0 && stats.first[j].value>0)stats.first[j]={margins[j],old,mark,d,m,a};
                }
            }
        }
        mark+=len;
    }
}
// Exhaust by increasing d. The suffix after a 101 block only allows ones.
static void enumerate(vector<int>& runs,int k,int left,int need,int stage,Stats& st){
    if(need>left || need>int(runs.size())-k)return;
    if(!left){check(runs,st);return;}
    if(k==int(runs.size()))return;
    enumerate(runs,k+1,left,need,stage,st);
    if(stage==2 && (k&1))return;
    for(int t=1;t<=left;t++){
        runs[k]=t+1;
        enumerate(runs,k+1,left-t,need-1,(k&1)?1:(stage?2:0),st);
    }
    runs[k]=1;
}
static void sample(Stats& st,int attempts){
    mt19937 rng(7814251);
    for(int r=0;r<attempts;r++){
        int p=6+rng()%20;
        vector<int> runs(2*p-1,1),chosen;
        int f=1+rng()%(p-1),u=f+rng()%(p-f);
        if(r%5==0)f=u=0;
        if(r%5==1)u=f;
        for(int k=0;k<2*p-1;k++){
            int a=1+k/2;
            if((k&1)?f<=a&&a<=u:a<=f||a>u)chosen.push_back(k);
        }
        shuffle(chosen.begin(),chosen.end(),rng); chosen.resize(6+rng()%(chosen.size()-5));
        for(int k:chosen)runs[k]=2;
        for(int t=0;t<r%21;t++)runs[chosen[1+rng()%(chosen.size()-1)]]++;
        if(2*p+int(chosen.size())+r%21<=105)check(runs,st);
    }
}
// Long repeated run stress. Put exactly six occupied runs, then
// extend each of them in turn to the edge of the tested d range.
static void spikes(Stats& st) {
    mt19937 rng(601264);
    for(int p=6;p<=28;p++)for(int r=0;r<100;r++){
        vector<int> chosen;
        int f=1+rng()%(p-1),u=f+rng()%(p-f);
        if(r%5==0)f=u=0;
        if(r%5==1)u=f;
        if(r%5==2)u=f=1;
        if(r%5==3){f=1;u=p-1;}
        for(int k=0;k<2*p-1;k++){
            int a=1+k/2;
            if((k&1)?f<=a&&a<=u:a<=f||a>u)chosen.push_back(k);
        }
        shuffle(chosen.begin(),chosen.end(),rng);
        chosen.resize(6);
        for(int k:chosen){
            vector<int> runs(2*p-1,1);
            for(int j:chosen)runs[j]=2;
            runs[k]+=72-p;
            check(runs,st);
        }
    }
}
int main(int argc,char** argv){
    if (argc!=3 || stoi(argv[1])<9 || stoi(argv[1])>15 || stoi(argv[2])<0 || stoi(argv[2])>24000) {
        cerr<<"usage: ordered_independent MAX_D(9..15) SAMPLES(0..24000)\\n";
        return 2;
    }
    start=clock();Stats st{};
    for(int d=9;d<=stoi(argv[1]);d++){
        for(int p=5;p<=d-4;p++){
            vector<int> runs(2*p-1,1);
            enumerate(runs,0,d+2-p,6,0,st);
        }
        st.report("through d="+to_string(d));
        cout<<"cpu "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    Stats adv{};sample(adv,stoi(argv[2]));adv.report("targeted");
    Stats spike{};spikes(spike);spike.report("spikes");
    cout<<"cpu "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
}
