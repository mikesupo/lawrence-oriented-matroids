"""Independent finite checks by direct circuit construction and witness search.
Python 3.10+. No Lean calls, recurrence, theorem data, or path search.
Each signed subset is a pair of disjoint label masks (positive, negative).
"""
from itertools import combinations
from math import comb

def require(p, why):
    if not p:
        raise ValueError(why)

def templates(r,n):
    # On a sorted basis the minor sign is the parity of the selected negative entries.
    data=[]
    for support in combinations(range(n),r+1):
        entries=[]
        for i,label in enumerate(support):
            cols=support[:i]+support[i+1:]
            bits=sum(1 << (a*n+b) for a,b in enumerate(cols))
            entries.append((i%2,bits,1<<label))
        data.append(entries)
    return data

def family(data,matrix):
    out=[]
    for entries in data:
        signs=[0,0]
        for parity,bits,label in entries:
            signs[parity ^ ((bits & matrix).bit_count()%2)] |= label
        out.append(tuple(signs))
        out.append(tuple(reversed(signs)))
    return frozenset(out)

def axioms(C):
    require((0,0) not in C,'C0')
    for p,m in C:
        require(p&m==0,'conflicting signs')
        require((m,p) in C,'C1')
        for q,l in C:
            if not (p|m) & ~(q|l):
                require((p,m) in ((q,l),(l,q)),'C2')
    tested=0
    # Both input orders are tried, with a positive sign in the first circuit.
    for p,m in C:
        for q,l in C:
            if (p,m)==(l,q):
                continue
            opp=p&l
            while opp:
                e=opp & -opp
                opp-=e
                pos=(p|q)&~e
                neg=(m|l)&~e
                tested+=1
                if not any(a&~pos==0 and b&~neg==0 for a,b in C):
                    return False,tested
    return True,tested

def run(r,n):
    data=templates(r,n)
    freq={}
    for m in range(1<<(r*n)):
        C=family(data,m)
        freq[C]=freq.get(C,0)+1
    obligations=0
    for C in freq:
        require(len(C)==2*comb(n,r+1),'number of circuits')
        require(len({p|m for p,m in C})==comb(n,r+1),'support count')
        require(all((p|m).bit_count()==r+1 for p,m in C),'circuit size')
        ok,k=axioms(C)
        require(ok,'C3')
        obligations+=k
    print(f'PASS r={r}, n={n}, {sum(freq.values())} matrices, {len(freq)} distinct labeled families, {obligations} C3 checks')
    if (r,n)==(2,4):
        C=family(data,0)
        X,Y,Z=(5,2),(10,4),(9,4)
        require({X,Y,Z}<=C,'diagram')
        witnesses={(p,m) for p,m in C if p&~13==0 and m&~4==0}
        require(witnesses=={Z},'elimination at 1')
        broken=frozenset((p,m) for p,m in C if (p|m)&2)
        require(len(C)-len(broken)==2 and not axioms(broken)[0],'damaged family')
        print('PASS removing the two circuits on {0,2,3} preserves C0-C2 and violates C3')

if __name__=='__main__':
    for case in [(2,4),(3,5),(3,6)]:
        run(*case)
