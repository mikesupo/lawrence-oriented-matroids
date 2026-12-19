// S.A.I.L. | Michael S. Moniz | Independent check, v0.4. C++17.
// No input table, predicted family, alternating formula or gap size.
// Usage: ./budgets [first_rank last_rank]  or  ./budgets --full r n
// --full turns off all pruning for small control cases.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Count=uint64_t;
void check(bool x){ if(!x) throw runtime_error("bounds or consistency check failed"); }
void plusInto(Count& dest,Count inc){ check(inc<=UINT64_MAX-dest);dest+=inc; }

// Budget b includes the current endpoint. E_b is a bit mask of possible
// endpoint flips among histories reaching the greatest row M_b.
struct State { array<int,3> M,E; };
struct Node {
    State s;
    array<int,8> next{};
    array<Count,31> good{};
};
using Term=pair<int,Count>;
using Hist=vector<Term>;
struct Hash {
    size_t operator()(Hist const& x)const{
        size_t h=0;
        for(auto [id,w]:x) h=(h*1000003u+id)*1000033u+w;
        return h; // unordered_map compares the full vector on collisions
    }
};
struct Machine{
    int r;
    vector<Node> nodes;
    int start;
    explicit Machine(int R):r(R){
        // Index zero is the absorbing failure state.
        nodes.emplace_back();
        map<array<int,6>,int> codes;
        auto intern=[&](State s){
            auto m=s.M,e=s.E;
            if(m[2]>=r) return 0;
            check(0<=m[0] && m[0]<=m[1] && m[1]<=m[2] && e[0]==1);
            auto [it,fresh]=codes.emplace(array<int,6>{m[0],e[0],m[1],e[1],m[2],e[2]},int(nodes.size()));
            if(fresh){Node v{}; v.s=s; v.good[0]=1; nodes.push_back(v);}
            return it->second;
        };
        start=intern({{0,0,0},{1,3,3}});
        // Local bit b gives the sign change in row M_b after reorientation.
        // Every physically consistent pattern is closed under complement.
        for(size_t id=1;id<nodes.size();++id){
            const State s=nodes[id].s;
            for(int p=0;p<8;p++){
                bool possible=true;
                for(int b=1;b<3;b++) if(s.M[b]==s.M[b-1] && (((p>>b)^(p>>(b-1)))&1))possible=false;
                if(!possible){ nodes[id].next[p]=-1; continue; }
                State v{};
                for(int b=0;b<=2;b++){
                    int best=-1,choices=0;
                    for(int f=0;f<=min(b,1);f++){
                        int a=b-f;
                        int needed=1^f^((p>>a)&1);
                        int value=s.M[a]+((s.E[a]>>needed)&1);
                        if(value>best){best=value;choices=0;}
                        if(value==best)choices|=1<<f;
                    }
                    v.M[b]=best; v.E[b]=choices;
                }
                int child=intern(v);
                nodes[id].next[p]=child;
            }
        }
        // Bottom-up bound. No shortcut for small maxima. The two
        // possible next signs use complementary patterns on the same rows.
        for(int t=1;t<=30;t++) for(size_t id=1;id<nodes.size();id++){
            Node &v=nodes[id];
            for(int p=0;p<4;p++){
                int x=v.next[p],y=v.next[7-p];
                if(x<0){check(y<0);continue;}
                check(y>=0);
                v.good[t]=max(v.good[t],nodes[x].good[t-1]+nodes[y].good[t-1]);
            }
        }
        acc.resize(nodes.size());
    }
    vector<Count> acc;
    vector<int> active;
    // Materialize a child, summing its full upper bound before testing.
    Count advance(Hist const& input,int rowmask,int remaining,Hist& out){
        active.clear();
        for(auto [i,k]:input){
            auto const& v=nodes[i];
            int p=0;
            for(int b=0;b<3;b++) p|=((rowmask>>v.s.M[b])&1)<<b;
            for(int q:{p,p^7}){
                int j=v.next[q];check(j>=0);
                if(j==0)continue;
                if(!acc[j])active.push_back(j);
                plusInto(acc[j],k);
            }
        }
        sort(active.begin(),active.end());
        out.clear();
        Count bound=0;
        for(int i:active){
            out.emplace_back(i,acc[i]);
            check(acc[i]<=(Count(1)<<(30-remaining)));
            bound+=acc[i]*nodes[i].good[remaining];
            acc[i]=0;
        }
        return bound;
    }
    Count score(int n,int i,int j){
        // All board cells zero except possibly (i,j). A single board bit
        // at row i toggles just the h-rows strictly below i in its gap.
        Hist a{{start,1}},b;
        Count v=0;
        for(int g=0;g<n-1;g++){
            int h=(g==j ? (1<<r)-(1<<(i+1)) : 0);
            v=advance(a,h,n-2-g,b);
            swap(a,b);
        }
        return v;
    }
    void solve(int n,bool full=false){
        const int w=n-r-1;
        Count alt=score(n,0,-1),single=0;
        for(int i=0;i<r-1;i++) for(int d=1;d<=w;d++){
            int j=i+d;
            // Require another cell in that column.
            if((i>0 && d<w)||(i+1<r-1 && d>1))
                single=max(single,score(n,i,j));
        }
        check(single>0 && single<alt);
        Count threshold=full?0:single;
        using Layer=unordered_map<Hist,Count,Hash>;
        Layer now,after;
        now[Hist{{start,1}}]=1;
        Hist child;
        for(int g=0;g<n-1;g++){
            // Generate h directly. Independently toggle each row i+1
            // with an active cell (i,g), using zero outside that interval.
            vector<int> columns(1,0);
            for(int i=r-2;i>=0;i--) if(1<=g-i && g-i<=w){
                int z=int(columns.size());
                for(int k=0;k<z;k++)columns.push_back(columns[k]|(1<<(i+1)));
            }
            after.clear();
            for(auto const& [profile,mult]:now) for(int mask:columns){
                Count bound=advance(profile,mask,n-2-g,child);
                if(bound>=threshold) plusInto(after[child],mult);
            }
            swap(now,after);
        }
        map<Count,Count> bins;
        for(auto const& [profile,mult]:now){
            Count words=0;
            for(auto term:profile) plusInto(words,term.second);
            plusInto(bins[2*words],mult);
        }
        // Output every occupied bin above the independently measured floor.
        for(auto [score_value,boards]:bins)
            cout<<r<<','<<n<<','<<2*alt<<','<<2*single<<','<<score_value<<','<<boards<<'\n';
        cout.flush();
    }
};
#ifndef SAIL_BUDGETS_TEST
int main(int argc,char**argv){
    cout<<"rank,n,alternating,best_nonconstant_single,score,boards\n";
    if(argc==4 && string(argv[1])=="--full"){
        int r=stoi(argv[2]),n=stoi(argv[3]);
        check(r>=6 && r<=17 && n>=r+3 && n<=31 && (r-1)*(n-r-1)<=22);
        Machine(r).solve(n,true);return 0;
    }
    check(argc==1 || argc==3);
    int a=argc==1?6:stoi(argv[1]),b=argc==1?17:stoi(argv[2]);
    check(6<=a && a<=b && b<=17);
    for(int r=a;r<=b;r++){
        Machine test(r);
        for(int n=r+3;n<=2*r-3;n++)test.solve(n);
        if(r==6 || r==7)test.solve(2*r-2);
    }
}
#endif
