// Michael S. Moniz | S.A.I.L. | Direct oracle for the supplementary update.
// Enumerate actual flip subsets. No relaxation or prefix merging here.
#define SAIL_BUDGETS_TEST
#include "SAIL_Roudneff_Budgets_v0_4.cpp"
#include <random>
using Word=vector<int>; // the masks already include the word's differences
void direct(const Machine& machine,const Word& w){
    int k=machine.start;
    for(int h:w){
        if(!k)break;
        auto const& v=machine.nodes.at(k);
        int pattern=0;
        for(int b=0;b<=2;b++) pattern+=((h>>v.s.M[b])&1)<<b;
        k=v.next.at(pattern);
        check(k>=0);
    }
    State actual{{-1,-1,-1},{0,0,0}};
    const int n=int(w.size())+1;
    auto test=[&](unsigned flags,int cost){
        int m=0;
        for(int g=0;g<n-1 && m<machine.r;g++){
            int x=(flags>>g)&1u,y=(flags>>(g+1))&1u;
            if( ((w[g]>>m)&1) != (x^y)) ++m;
        }
        for(int b=cost;b<=2;b++){
            if(m>actual.M[b]){actual.M[b]=m; actual.E[b]=0;}
            if(m==actual.M[b])actual.E[b]|=1<<((flags>>(n-1))&1u);
        }
    };
    test(0,0);
    for(int i=0;i<n;i++){
        test(1u<<i,1);
        for(int j=0;j<i;j++)test((1u<<i)|(1u<<j),2);
    }
    check((actual.M[2]==machine.r)==(k==0));
    if(k){
        State found=machine.nodes.at(k).s;
        check(found.M==actual.M && found.E==actual.E);
    }
}
int main(){
    Machine six(6);
    Count total=0;
    for(int code=0;code<1024;code++){
        Word base(8,0);
        for(int row=0;row<5;row++)for(int d=1;d<=2;d++){
            if((code>>(2*row+d-1))&1)
                for(int i=row+1;i<6;i++)base[row+d]^=1<<i;
        }
        for(int diff=0;diff<256;diff++){
            Word w=base;
            for(int j=0;j<8;j++) if((diff>>j)&1)w[j]^=63;
            direct(six,w);
            ++total;
        }
    }
    cout<<"PASS all "<<total<<" board and difference-word pairs at (6,9)\n";
    std::mt19937 rng(79439);
    int count=0;
    for(int r=6;r<=17;r++){
        Machine model(r);
        for(int n=r+3;n<=2*r-3+(r<=7);n++) for(int t=0;t<300;t++){
            int gaps=t%2 ? int(rng()%n) : n-1;
            Word w(gaps);
            for(int &mask:w)mask=int(rng()%(1u<<r));
            direct(model,w); ++count;
        }
    }
    cout<<"PASS "<<count<<" seeded mask sequences, 300 per case, full lengths and prefixes\n";
}
