"""Michael S. Moniz / S.A.I.L. / Comparison of the two searches.
Python 3.10+, standard library only. Run in the bundle directory.
python3 -I SAIL_Roudneff_Compare_v0_4.py ./budgets raw.csv budgets.csv
When no csv arguments are given, compare the two supplied tables.
The executable rechecks unpruned control distributions in both modes.
"""
import csv,io,sys,subprocess
from pathlib import Path
from collections import defaultdict
def require(ok,why):
    if not ok: raise ValueError(why)
def parse(lines):
    before=defaultdict(dict)
    known={}
    for row in csv.reader(lines):
        if row[0]=='rank': continue
        r,n,a,s,value,b=map(int,row)
        require(known.setdefault((r,n),(a,s))==(a,s),'inconsistent header data')
        require(value not in before[r,n] and b>0,'duplicate or empty bin')
        before[r,n][value]=b
    return dict(before),known
def main():
    require(len(sys.argv) in [2,4],'give path to compiled budgets and optional csv pair')
    exe=str(Path(sys.argv[1]).resolve())
    raw,alt=sys.argv[2:] or ['expected_raw.csv','expected_budgets.csv']
    original={}
    for v in csv.DictReader(Path(raw).read_text().splitlines()):
        r,n,b,m,s,u,c,l,h,o,x,p=map(int,v.values())
        require((r,n) not in original and (r-1)*(n-r-1)==b and m-s==(4 if r==6 else (r-3)*(r-4)),'invalid row')
        require(c==l==h==1<<(n-3) and o==0 and u>=m,'terminal counts')
        original[r,n]={m:c,s:l+h}
    extra,headers=parse(Path(alt).read_text().splitlines())
    cases={(r,n) for r in range(6,18) for n in range(r+3,2*r-2)}|{(6,10),(7,12)}
    require(original.keys()==cases,'wrong parameters')
    require(extra==original,'upper tails disagree')
    for key in cases:
        require(headers[key]==(max(original[key]),min(original[key])),'wrong threshold')
    print('PASS 80 full upper tails, all scores and multiplicities, including 33 cases at ranks 15-17')
    census=defaultdict(dict)
    for row in csv.reader(Path('SAIL_Roudneff_Census_v0_2.csv').read_text().splitlines()[1:]):
        r,n,k,t=map(int,row)
        require(k not in census[r,n],'duplicate in census')
        census[r,n][k]=t
    require(len(census)==12,'missing circuit census cases')
    nbins,boards,nfull=0,0,0
    for (r,n),hist in sorted(census.items()):
        bits=(r-1)*(n-r-1)
        require(sum(hist.values())==1<<bits,'incomplete census')
        require({v:hist[v] for v in sorted(hist)[-2:]}==extra[r,n],'direct top two')
        if bits>22: continue
        text=subprocess.check_output([exe,'--full',str(r),str(n)],text=True)
        got,_=parse(io.StringIO(text))
        require(got=={(r,n):hist},f'direct histogram disagreement {r} {n}')
        print(f'PASS unpruned ({r},{n}) {len(hist)} bins, {1<<bits} boards')
        nbins+=len(hist); boards+=1<<bits; nfull+=1
    print(f'PASS top two in 12 direct distributions, {nfull} complete distributions with {nbins} bins and {boards} boards')
if __name__=='__main__':
    main()
