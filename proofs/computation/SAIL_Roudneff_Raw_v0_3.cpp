// S.A.I.L. Research | Michael S. Moniz | profile search v0.3
// C++17. Classify all labeled boards scoring at least the proposed second value.
// No label permutations, no complement reduction on masks, no board sampling.
// Build: g++ -std=c++17 -O3 SAIL_Roudneff_Raw_v0_3.cpp -o raw
// Run: ./raw                 (optional rank bounds: ./raw 6 11)
// Multiplicities of boards are kept separately from counts of sign words.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using State = array<int,5>;
using Profile = vector<pair<int,I>>;
enum Kind { CONSTANT, LEFT, RIGHT, OTHER };
using Tally = array<uint64_t,4>;
void need(bool b, const char *why) { if (!b) throw runtime_error(why); }
void add(uint64_t &a,uint64_t b) {
    need(UINT64_MAX-a >= b,"board multiplicity overflow");
    a+=b;
}

struct Search {
    int r,n;
    // Live states are coded by base-r digits. A dead state has code -1.
    vector<int> index;
    struct Node {
        State s;
        array<I,31> u;
        Node(State a):s(a) {u.fill(-1);}
    };
    vector<Node> nodes;
    int id(State s) {
        int key=0;
        for (int x:s) {
            if (x>=r) return -1;
            key=r*key+x;
        }
        if(index[key]<0) {
            index[key]=int(nodes.size());
            nodes.emplace_back(s);
        }
        return index[key];
    }
    // All entries in the same row always see the same bit.
    State advance(State s, int h, int bit) const {
        auto inc=[&](int x,int f){return x+(((h>>x)&1)^bit^f);};
        auto [a,b,c,d,e]=s;
        return {inc(a,0),max(inc(b,0),inc(d,1)),max(inc(c,0),inc(e,1)),
                inc(a,1),max(inc(b,1),inc(d,0))};
    }
    I upper(int t,int k) {
        if(t<0 || t>30) throw runtime_error("gap index outside table");
        if(k<0) return 0;
        if(t==0) return 1;
        if(nodes[k].u[t]>=0) return nodes[k].u[t];
        State s=nodes[k].s;
        I best=0;
        if (*max_element(s.begin(),s.end())+t<r) best=I(1)<<t;
        else {
            State rows=s;
            sort(rows.begin(),rows.end());
            int m=unique(rows.begin(),rows.end())-rows.begin();
            for(int b=0;b<(1<<m);b++) {
                int h=0;
                for(int j=0;j<m;j++) if((b>>j)&1) h|=1<<rows[j];
                int x=id(advance(s,h,0)),y=id(advance(s,h,1));
                I v0=upper(t-1,x),v1=upper(t-1,y);
                best=max(best,v0+v1);
            }
        }
        return nodes[k].u[t]=best;
    }
    I potential(const Profile &p,int t) {
        I v=0;
        for(auto [k,c]:p) v+=c*upper(t,k);
        return v;
    }
    // The decrease in the potential contributed by each state is
    // nonnegative. Stop as soon as the new potential must fall below S.
    bool extend(const Profile &p,int h,int t,I slack,Profile &out) {
        out.clear();
        for(auto [k,c]:p) {
            State s=nodes[k].s;
            int x=id(advance(s,h,0)),y=id(advance(s,h,1));
            I ux=upper(t,x),uy=upper(t,y);
            I loss=upper(t+1,k)-ux-uy;
            need(loss>=0,"negative loss");
            slack-=c*loss;
            if(slack<0) return false;
            if(ux) out.emplace_back(x,c);
            if(uy) out.emplace_back(y,c);
        }
        sort(out.begin(),out.end());
        size_t m=0;
        for(auto entry:out) {
            if(m && out[m-1].first==entry.first) out[m-1].second+=entry.second;
            else out[m++]=entry;
        }
        out.resize(m);
        return true;
    }
    static I choose(int a,int b) {
        if(b<0 || b>a) return 0;
        I k=1;
        for(int i=1;i<=b;i++) k=k*(a-i+1)/i;
        return k;
    }
    I quillHalf() const {
        int t=n+1-r,u=r-3;
        I v=choose(n-2*t,t)+2*choose(n-2*t-1,t-1)+choose(u,t+2)
            +choose(u-1,t+1)+n*choose(u,t);
        for(int i=0;i<=r-5;i++) v+=choose(n-1,i);
        return v;
    }
    void solve(int R,int N) {
        r=R; n=N;
        need(6<=r && r<=17 && r+3<=n && n<=31,"outside scope");
        index.assign(r*r*r*r*r,-1); nodes.clear();
        int w=n-r-1;
        I M=quillHalf(),S=M-(r==6 ? 2:(r-3)*(r-4)/2);
        need(M>S && S>0,"invalid threshold");
        int initial=id({0,0,0,0,0});
        I root=upper(n-1,initial);
        map<Profile,Tally> live;
        live[Profile{{initial,1}}]={1,0,0,0};
        uint64_t tested=0; size_t peak=0;
        Profile out;
        for(int j=0;j<n-1;j++) {
            int lo=max(0,j-w),hi=min(j,r-1),full=(1<<(hi-lo))-1;
            struct Column {int mask; Kind kind;};
            vector<Column> cols;
            for(int b=0;b<=full;b++) {
                int h=0,bit=0;
                for(int i=0;i<r;i++) {
                    if(lo<i && i<=hi) bit^=(b>>(i-lo-1))&1;
                    h|=bit<<i;
                }
                auto single=[&](int i,int col) {
                    if(j!=col || i<lo || i>=hi) return false;
                    int x=1<<(i-lo);
                    return b==x || b==(full^x);
                };
                Kind kind=OTHER;
                if(b==0 || b==full) kind=CONSTANT;
                else if(r==6 ? single(2,3):single(0,w)) kind=LEFT;
                else if(r==6 ? single(2,n-5):single(r-2,r-1)) kind=RIGHT;
                cols.push_back({h,kind});
            }
            map<Profile,Tally> next;
            for(const auto &kv:live) {
                const auto &p=kv.first;
                I slack=potential(p,n-1-j)-S;
                need(slack>=0,"invalid parent");
                for(auto [h,kind]:cols) {
                    add(tested,1);
                    if(!extend(p,h,n-2-j,slack,out)) continue;
                    Tally &dst=next[out];
                    for(int q=0;q<4;q++) {
                        int to=kind==CONSTANT?q:(q==CONSTANT?int(kind):int(OTHER));
                        add(dst[to],kv.second[q]);
                    }
                }
            }
            live.swap(next);
            peak=max(peak,live.size());
        }
        Tally total{};
        for(const auto &kv: live) {
            I v=potential(kv.first,0);
            for(int q=0;q<4;q++) if(kv.second[q]) {
                need(q!=OTHER,"unexpected competitive board");
                need(v==(q==CONSTANT?M:S),"wrong final score");
                add(total[q],kv.second[q]);
            }
        }
        uint64_t expected=uint64_t(1)<<(n-3);
        need(total==Tally{expected,expected,expected,0},"class count mismatch");
        cout<<r<<','<<n<<','<<w*(r-1)<<','<<2*M<<','<<2*S<<','<<2*root;
        for(auto a:total) cout<<','<<a;
        cout<<','<<tested<<','<<peak<<endl;
    }
};
int main(int argc,char **argv) {
    int a=6,b=17;
    need(argc==1||argc==3,"use ./raw or ./raw rmin rmax");
    if(argc==3){a=stoi(argv[1]); b=stoi(argv[2]);}
    need(6<=a && a<=b && b<=17,"invalid range");
    cout<<"r,n,bits,maximum,second,root_upper,constant,left,right,other,extensions,peak_profiles"<<endl;
    Search solver;
    for(int r=a;r<=b;r++) {
        for(int n=r+3;n<=2*r-3;n++) solver.solve(r,n);
        if(r==6 || r==7) solver.solve(r,2*r-2);
    }
}
