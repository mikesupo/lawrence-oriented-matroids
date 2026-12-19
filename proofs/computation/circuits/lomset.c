/* Count k-neighborly reorientations of rank r Lawrence oriented matroids on n
   elements, one representative matrix per chessboard (code in [lo,hi)).
   Usage: lomcount r n k lo hi T out_prefix
   Boards whose count is >= T get an exact count; others are only known < T.
   Writes out_prefix.sum (summary) and out_prefix.hist (exact values >= T)
   and out_prefix.top (lines "code value" for EVERY board with value >= T).
   Review 03 variant of lomcount.c: only the list file differs. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static int r, n, k, nsq, nsup, W;
static int sqi[64], sqj[64];
static int sup[4096][16];
static uint64_t *table;   /* [nsup][2^r][W] */

static int popc(uint64_t x){ return __builtin_popcountll(x); }

static void build_matrix(uint64_t code, int A[16][32]){
  int col[16][32];
  for(int i=0;i<r-1;i++) for(int j=0;j<n-1;j++) col[i][j]=1;
  for(int b=0;b<nsq;b++) if((code>>b)&1ULL) col[sqi[b]][sqj[b]]=-1;
  for(int i=0;i<r;i++) for(int j=0;j<n;j++) A[i][j]=1;
  for(int i=0;i<r-1;i++) for(int j=0;j<n-1;j++)
    A[i+1][j+1]=col[i][j]*A[i][j]*A[i][j+1]*A[i+1][j];
}

static int count_board(uint64_t code, int T, int *exact){
  int A[16][32];
  build_matrix(code, A);
  uint64_t bad[1024];   /* lomcount.c had 256: n <= 14 only */
  memset(bad,0,sizeof(uint64_t)*W);
  int total = 1<<n;
  for(int s=0;s<nsup;s++){
    int sg=1, p=0;
    for(int t=0;t<r;t++){
      sg = -sg*A[t][sup[s][t]]*A[t][sup[s][t+1]];
      if(sg>0) p |= 1<<t;           /* bit t <-> local position t+1 */
    }
    const uint64_t *row = table + ((size_t)s*(1u<<r) + p)*W;
    for(int w=0;w<W;w++) bad[w]|=row[w];
    if(T>0 && (s&15)==15){
      int bc=0; for(int w=0;w<W;w++) bc+=popc(bad[w]);
      if(total-bc < T){ *exact=0; return total-bc; }
    }
  }
  int bc=0; for(int w=0;w<W;w++) bc+=popc(bad[w]);
  *exact=1; return total-bc;
}

int main(int argc,char**argv){
  if(argc<8){fprintf(stderr,"usage\n");return 2;}
  r=atoi(argv[1]); n=atoi(argv[2]); k=atoi(argv[3]);
  uint64_t lo=strtoull(argv[4],0,10), hi=strtoull(argv[5],0,10);
  int T=atoi(argv[6]); const char*out=argv[7];
  nsq=0;
  for(int i=0;i<r-1;i++) for(int j=i+1;j<=n-r+i-1;j++){sqi[nsq]=i;sqj[nsq]=j;nsq++;}
  /* supports: (r+1)-subsets in lexicographic order */
  nsup=0; int c[16]; for(int i=0;i<=r;i++) c[i]=i;
  while(1){
    for(int i=0;i<=r;i++) sup[nsup][i]=c[i]; nsup++;
    int i=r; while(i>=0 && c[i]==n-r-1+i) i--; if(i<0) break;
    c[i]++; for(int j=i+1;j<=r;j++) c[j]=c[j-1]+1;
  }
  W = (1<<n)/64; if(W<1) W=1;
  if(W>1024){fprintf(stderr,"n too large (n <= 16)\n");return 2;}
  size_t npat = 1u<<r;
  table = calloc((size_t)nsup*npat*W, sizeof(uint64_t));
  if(!table){fprintf(stderr,"alloc\n");return 1;}
  #pragma omp parallel for schedule(dynamic)
  for(int s=0;s<nsup;s++){
    for(int R=0;R<(1<<n);R++){
      int x=0; for(int t=0;t<=r;t++) if((R>>sup[s][t])&1) x|=1<<t;
      for(size_t pp=0;pp<npat;pp++){
        int P = 1 | ((int)pp<<1);          /* local positive set, position 0 positive */
        int a = popc((uint64_t)((P ^ x) & ((1<<(r+1))-1)));  /* positives after reorienting by R */
        if(a<=k || a>=r+1-k)
          table[((size_t)s*npat+pp)*W + (R>>6)] |= 1ULL<<(R&63);
      }
    }
  }
  int ex0; int cval = count_board(0, 0, &ex0);
  long long nb=0, above=0, equal=0, cut=0;
  long long hist[70000]; memset(hist,0,sizeof(hist));
  char fn[512]; snprintf(fn,sizeof fn,"%s.top",out);
  FILE*ties=fopen(fn,"w");
  int maxf=-1;
  #pragma omp parallel
  {
    long long *lhist = calloc(70000, sizeof(long long));
    long long lnb=0,labove=0,lequal=0,lcut=0; int lmax=-1;
    #pragma omp for schedule(dynamic,4096)
    for(long long code=lo; code<(long long)hi; code++){
      int ex; int f=count_board((uint64_t)code,T,&ex);
      lnb++;
      if(!ex){lcut++; continue;}
      lhist[f]++;
      if(f>lmax) lmax=f;
      if(f>cval) labove++;
      if(f==cval) lequal++;
      if(f>=T){
        #pragma omp critical
        fprintf(ties,"%lld %d\n",code,f);
      }
    }
    #pragma omp critical
    { nb+=lnb; above+=labove; equal+=lequal; cut+=lcut; if(lmax>maxf) maxf=lmax;
      for(int v=0;v<70000;v++) hist[v]+=lhist[v]; }
    free(lhist);
  }
  fclose(ties);
  snprintf(fn,sizeof fn,"%s.sum",out);
  FILE*fs=fopen(fn,"w");
  fprintf(fs,"r=%d n=%d k=%d lo=%llu hi=%llu T=%d c=%d boards=%lld cut_below_T=%lld exact=%lld max_exact=%d above_c=%lld equal_c=%lld squares=%d supports=%d\n",
    r,n,k,(unsigned long long)lo,(unsigned long long)hi,T,cval,nb,cut,nb-cut,maxf,above,equal,nsq,nsup);
  fclose(fs);
  snprintf(fn,sizeof fn,"%s.hist",out);
  FILE*fh=fopen(fn,"w");
  for(int v=0;v<70000;v++) if(hist[v]) fprintf(fh,"%d %lld\n",v,hist[v]);
  fclose(fh);
  return 0;
}
