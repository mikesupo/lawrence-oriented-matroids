#!/usr/bin/env python3
"""S.A.I.L. Research | Michael S. Moniz | Controls, v0.2
Run alongside the two search programs. Standard library, Python 3.10+.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path
base = Path(__file__).resolve().parent
split = run_path(str(base/'SAIL_Roudneff_Split_Circuits_v0_2.py'))
def require(value,why):
    if not value:
        raise RuntimeError(why)

def direct(r,n):
    # Return a slow oracle using all signed maximal minors of each support.
    # The bit at position x represents the reorientation with subset mask x.
    full = (1 << n)-1
    t = n-r-1
    supports = []
    for J in combinations(range(n),r+1):
        S = sum(1<<x for x in J)
        freebits = sum(1<<i for i in range(1<<n) if i & S == 0)
        diffs = [0]+[1<<i for i in J]+[(1<<i)|(1<<j) for i,j in combinations(J,2)]
        @cache
        def small(negative,S=S,free=freebits,diffs=diffs):
            bad = 0
            for v in diffs:
                bad |= free << (negative ^ v)
                bad |= free << (S ^ negative ^ v)
            return bad
        minors = [(i,1<<J[i],J[:i]+J[i+1:]) for i in range(r+1)]
        supports.append((minors,small))
    def evaluate(code):
        A = [[0]*n for _ in range(r)]
        for i in range(r-1):
            for j in range(n-1):
                bit = ((code>>(i*t+j-i-1))&1) if 1<=j-i<=t else 0
                A[i+1][j+1] = bit ^ A[i+1][j] ^ A[i][j] ^ A[i][j+1]
        union = 0
        for minors,small in supports:
            neg = 0
            for k,flag,J in minors:
                bit = k&1
                for i,j in enumerate(J):
                    bit ^= A[i][j]
                if bit:
                    neg |= flag
            union |= small(neg)
        return full+1-union.bit_count()
    return evaluate

def split_hist(r,n):
    L,R=[split['half_profiles'](r,n,side) for side in (False,True)]
    return split['combine'](r,n,L,R)[0]

def test():
    six = direct(6,9)
    require(Counter(six(code) for code in range(1024))==split_hist(6,9),
            'small complete histogram')
    print('PASS (6,9) complete signed-minor histogram against split circuits')
    r,n=7,12
    hist = split_hist(r,n)
    require(sum(hist.values())==2**24 and sorted(hist)[-2:]==[122,134]
            and hist[122]==1024 and hist[134]==512,'rank seven distribution')
    p = n-r-1
    predicted = set()
    for mask in range(1<<(n-3)):
        code = 0
        for i in range(r-1):
            for offset in range(1,p+1):
                j = i+offset
                code |= ((mask>>(j-1))&1) << (p*i+offset-1)
        predicted.add(code ^ (1<<(p-1)))
        predicted.add(code ^ (1<<((r-2)*p)))
    oracle = direct(r,n)
    require(len(predicted)==hist[122] and all(oracle(c)==122 for c in predicted),
            'rank seven second-value codes')
    print('PASS (7,12) entire distribution totals 2^24 boards, maximum 134, second 122')
    print('PASS (7,12) all 1024 predicted second-value boards by signed minors')
    def B(x,j):
        return comb(x,j) if x>=j>=0 else 0
    pairs=0
    for r in range(5,120):
        for n in range(r+1,260):
            t,u,m=n+1-r,r-3,n-1
            L=B(n-2*t,t)+2*B(n-2*t-1,t-1)
            M=B(u,t+2)+B(u-1,t+1)+n*B(u,t)
            H1=B(m-2*(t-1)-2,t-1)
            H2=B(m-2*t+2,t)-B(m-2*t,t-2)
            H3=B(u+1,t+1)+(u+1)*B(u-1,t-1)
            H4=B(u,t+2)+u*B(u,t)
            require((L,M)==(H1+H2,H3+H4),'Quill correction terms')
            pairs += 1
    print(f'PASS agreement of the two separate Quill identities for {pairs} pairs')

if __name__=='__main__':
    test()
