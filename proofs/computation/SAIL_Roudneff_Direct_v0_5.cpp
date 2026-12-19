// Michael S. Moniz | S.A.I.L. | Supplementary high-rank control, 0.5
// Fixed w=2. No search for extremizers. Compare individual sign words
// using (1) signed maximal minors and (2) direct greedy traversal with
// Hamming distance <= 2. Compare the count to the page-10 budget program.
// The sample consists of every board at distance <= 2 from four specified
// column-constant backgrounds. There is no claim to represent all boards.
#define SAIL_BUDGETS_TEST
#include "SAIL_Roudneff_Budgets_v0_4.cpp"
#include <set>
using U=uint32_t;
using Flags=vector<unsigned char>;
struct Control {
    int r,n,all;
    vector<int> h;
    Flags byMinor,byWalk;
    Machine budget;
    explicit Control(int rank):r(rank),n(rank+3),all(1<<n),h(n-1),byMinor(all),byWalk(all),budget(r){
        check(13<=r && r<=17);
    }
    // Mark failure for k=2 (bit 1) and a one-signed circuit (bit 2).
    // In the direct calculation there are exactly two omitted labels.
    void minors(U code){
        int a[17][20]={};
        for(int i=0;i<r-1;i++) for(int j=0;j<n-1;j++){
            int v=(j==i+1 || j==i+2) ? int((code>>(i+j-1))&1u) : 0;
            a[i+1][j+1]=v^a[i][j]^a[i][j+1]^a[i+1][j];
        }
        for(int u=0;u<n;u++)for(int v=0;v<u;v++){
            int s[18],length=0;
            for(int x=0;x<n;x++)if(x!=u && x!=v)s[length++]=x;
            check(length==r+1);
            int neg=0;
            for(int k=0;k<length;k++){
                int sign=k&1;
                for(int i=0;i<r;i++)sign^=a[i][s[i+(i>=k)]];
                neg|=sign<<s[k];
            }
            for(int base:{neg,neg^(all-1)})for(int off:{0,1<<u,1<<v,(1<<u)|(1<<v)}){
                int z=base^off;
                byMinor[z]=3;
                for(int i=0;i<length;i++){
                    int y=z^(1<<s[i]);
                    byMinor[y]|=1;
                    for(int j=0;j<i;j++)byMinor[y^(1<<s[j])]|=1;
                }
            }
        }
    }
    // A word hitting r changes spoils itself and all words differing
    // at one or two labels. The recursion does not consult the minors.
    void walk(int g,int row,int z){
        if(row+(n-1-g)<r)return;
        if(g==n-1){
            check(row==r);
            byWalk[z]=3;
            for(int i=0;i<n;i++){
                int a=z^(1<<i);
                byWalk[a]|=1;
                for(int j=0;j<i;j++)byWalk[a^(1<<j)]|=1;
            }
            return;
        }
        for(int y=0;y<2;y++){
            int add=(row<r)?(((h[g]>>row)^(z>>g)^y)&1):0;
            walk(g+1,row+add,z|(y<<(g+1)));
        }
    }
    int verify(U code){
        fill(byMinor.begin(),byMinor.end(),0);
        fill(byWalk.begin(),byWalk.end(),0);
        minors(code);
        fill(h.begin(),h.end(),0);
        for(int b=0;b<2*(r-1);b++)if((code>>b)&1u){
            int i=b/2,g=i+1+(b%2);
            for(int x=i+1;x<r;x++)h[g]^=1<<x;
        }
        walk(0,0,0);walk(0,0,1);
        if(byMinor!=byWalk)throw runtime_error("word disagreement at r="+to_string(r)+" code="+to_string(code));
        int value=int(count(byMinor.begin(),byMinor.end(),0));
        Hist p{{budget.start,1}},q;
        Count last=0;
        for(int g=0;g<n-1;g++){
            last=budget.advance(p,h[g],n-2-g,q);p.swap(q);
        }
        check(2*last==Count(value));
        return value;
    }
    void run(){
        int bits=2*(r-1);
        set<U> sample;
        for(int a=0;a<=1;a++)for(int b=0;b<=1;b++){
            U base=0;
            for(int i=0;i<r-1;i++)for(int d=1;d<=2;d++)
                if(a^(b&((i+d)%2)))base|=U(1)<<(2*i+d-1);
            sample.insert(base);
            for(int i=0;i<bits;i++){
                U one=base^(U(1)<<i);sample.insert(one);
                for(int j=0;j<i;j++)sample.insert(one^(U(1)<<j));
            }
        }
        check(sample.size()==size_t(4*(1+bits+bits*(bits-1)/2)));
        map<int,int> hist;
        for(U code:sample)++hist[verify(code)];
        check(hist.size()>2);
        cout<<r<<','<<n<<','<<sample.size()<<','<<Count(all)*sample.size()<<','
            <<hist.rbegin()->first<<','<<next(hist.rbegin())->first<<",PASS"<<endl;
    }
};
int main(){
    cout<<"rank,n,selected_boards,board_word_pairs,largest_in_sample,second_in_sample,word_and_count_checks"<<endl;
    for(int r=13;r<=17;r++)Control(r).run();
}
