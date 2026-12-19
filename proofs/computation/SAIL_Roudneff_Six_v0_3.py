#!/usr/bin/env python3
"""Michael S. Moniz | S.A.I.L. | v0.3.  Python 3.10+, standard library.
Independent of C++ iteration. Test the rank-six bases with signed minors
and the two endpoint deletions by compatibility of every vertical edge.
Run from the directory with the two v0.2 circuit programs.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path
direct = run_path(str(Path(__file__).with_name('SAIL_Roudneff_Controls_v0_2.py')))['direct']

def require(v,msg):
    if not v:
        raise ValueError(msg)

def encode(n,i,j):
    return 1 << (i*(n-7)+j-i-1)

def bases(n):
    w=n-7
    f=direct(6,n)
    left,right=encode(n,2,3),encode(n,2,n-5)
    predicted={}
    for col in range(1<<(n-3)):
        a=sum(encode(n,i,i+t) for i in range(5) for t in range(1,w+1)
              if col & (1<<(i+t-1)))
        for change,score in [(0,2*n),(left,2*n-4),(right,2*n-4)]:
            require(a^change not in predicted,'collision')
            predicted[a^change]=score
    observed={}
    for b in range(1<<(5*w)):
        y=f(b)
        if y>=2*n-4:
            observed[b]=y
    require(observed==predicted,'explicit-minor set')
    print(f'PASS (6,{n}) signed minors, all {1<<(5*w)} boards, exact sets {sorted(Counter(observed.values()).items())}, f(W)={f(left)}')

# Each key (i,j) names the adjacent cells (i,j),(i+1,j).
# Every vertical XOR vector specifies a board up to its column colors.
def edges(n,exception=None,shift=0):
    return {(i,j+shift):int(exception in [(i,j),(i+1,j)])
            for i in range(4) for j in range(i+2,i+n-6)}

def compatibility(n):
    opts=[None,(2,3),(2,n-6)] # on n-1 labels
    patterns=set()
    for last,first in product(opts,repeat=2):
        a,b=edges(n-1,last),edges(n-1,first,1)
        require(a.keys() | b.keys()==edges(n).keys(),'edge coverage')
        if any(a[k]!=b[k] for k in a.keys() & b.keys()):
            continue
        patterns.add(frozenset(k for k,v in (a|b).items() if v))
    l,r=(1,3),(2,n-5)
    require(patterns=={frozenset(s) for s in [[],[l],[r],[l,r]]},'compatible patterns')
    # Deleting label 5 retains every gap below 4 and shifts gaps above 5.
    # The new gap 4 can be arbitrary and cannot affect these two edges.
    inherited={(i,j-int(j>5)) for i,j in [l,r] if j not in [4,5]}
    require(len({j for i,j in inherited})==2 and inherited<=edges(n-1).keys(),'interior deletion')

def interior(n):
    # Test each background with both exceptions by deleting label 5 from
    # the actual matrix. Check inherited differences without using edges().
    w=n-7
    for col in range(1<<(n-3)):
        A=[[0]*n for _ in range(6)]
        for i in range(5):
            for j in range(n-1):
                cell=0
                if 1<=j-i<=w:
                    cell=((col>>(j-1)) & 1) ^ int(i==2 and j in [3,n-5])
                A[i+1][j+1]=A[i+1][j]^A[i][j]^A[i][j+1]^cell
        for row in A:
            row.pop(5)
        bad=set()
        for j in range(n-2):
            bits={A[i][j]^A[i+1][j]^A[i][j+1]^A[i+1][j+1] for i in range(5)
                  if 1<=j-i<=w-1}
            if len(bits)>1:
                bad.add(j)
        require({3,n-6}<=bad,'surviving columns')
    print(f'PASS (6,{n}) interior deletion on all {1<<(n-3)} backgrounds with two exceptions, both gaps remain nonconstant')

if __name__=='__main__':
    for n in [9,10]:
        bases(n)
    for n in range(11,201):
        compatibility(n)
    print('PASS (6,11..200) all nine endpoint pattern pairs per size, four compatible patterns, double ruled out by deletion of 5')
    for n in range(11,17):
        interior(n)
