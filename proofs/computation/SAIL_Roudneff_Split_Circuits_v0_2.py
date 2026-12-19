#!/usr/bin/env python3
"""S.A.I.L. Research | Michael S. Moniz | Split census v0.2
Full distributions by circuit signs on two disjoint halves.
Python 3.10+ standard library. No input files, downloads or external packages.
Run with python3 -I SAIL_Roudneff_Split_Circuits_v0_2.py > census.csv
Diagnostics go to stderr. Use --quick to omit the three larger checks.

The cases below have at most 14 elements, halves of at most seven elements,
and at most five possible split sizes. Packing uses 16-bit fields throughout.
No use of the greedy matching test, Bellman estimates, normalized prefixes,
thresholds for pruning, or a presumed maximum during the computation.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from struct import Struct
import sys

# Expected maxima are only checked after computing the whole distribution.
CASES = {(6,9):18, (7,10):112, (7,11):112, (8,11):462, (8,12):488, (8,13):598,
         (9,12):1494, (9,13):1744, (9,14):2214, (10,13):4134,
         (10,14):5352, (11,14):10320}

def require(test, why):
    if not test:
        raise ValueError(why)

def cells(r,n,j):
    """Each pair gives the row and the bit index in the row-major board code."""
    w = n-r-1
    return [(i,w*i+(j-i-1)) for i in range(r-1) if 1 <= j-i <= w]

def half_profiles(r,n,right):
    p, q = n//2, n-n//2
    size, origin = (q,p) if right else (p,0)
    bits = [(j,i,b) for j in range(size-1) for i,b in cells(r,n,origin+j)]
    lanes = Struct('<' + str(1 << size) + 'H')
    ones = int.from_bytes(lanes.pack(*([1]*(1 << size))), 'little')
    @cache
    def within(support,negative):
        dist = [((x ^ negative) & support).bit_count() for x in range(1 << size)]
        return tuple(int.from_bytes(lanes.pack(*(d<=k for d in dist)), 'little')
                     for k in range(3))
    parts = {d:[(s,sum(1 << a for a in s)) for s in combinations(range(size),d)]
             for d in range(1,size+1)}
    profiles = defaultdict(list)
    for number in range(1 << len(bits)):
        code = 0
        # Row signs are bits. Set the column closest to the cut all positive.
        col = [0]*size
        for k,(j,i,b) in enumerate(bits):
            if (number >> k) & 1:
                code |= 1 << b
                col[j+int(right)] ^= (1 << r) - (2 << i)
        if right:
            for j in range(1,size):
                col[j] ^= col[j-1]
        else:
            for j in range(size-2,-1,-1):
                col[j] ^= col[j+1]

        scores = 0
        for ell in range(r+1-q,p+1):
            length = r+1-ell if right else ell
            zero = one = two = 0
            for s,support in parts[length]:
                # Last left sign +A(ell-1,x), first right sign -A(ell-1,y).
                # Within each half propagate by the adjacent circuit ratio.
                if right:
                    sign = 1 ^ ((col[s[0]] >> (ell-1)) & 1)
                    neg = sign << s[0]
                    for t in range(1,length):
                        sign ^= 1 ^ (((col[s[t-1]] ^ col[s[t]]) >> (ell+t-1)) & 1)
                        neg |= sign << s[t]
                else:
                    sign = (col[s[-1]] >> (ell-1)) & 1
                    neg = sign << s[-1]
                    for t in range(ell-2,-1,-1):
                        sign ^= 1 ^ (((col[s[t]] ^ col[s[t+1]]) >> t) & 1)
                        neg |= sign << s[t]
                a,b,c = within(support,neg)
                zero |= a
                one |= b
                two |= c
            # Each lane is min(3, minimum negative count). No borrow.
            scores = (scores << 2) + (3*ones - zero - one - two)
        values = lanes.unpack(scores.to_bytes(lanes.size,'little'))
        # Complementing the internal word exchanges positive and negative counts.
        profile = Counter(zip(values,reversed(values)))
        profiles[tuple(sorted(profile.items()))].append(code)
    require(sum(map(len,profiles.values())) == 1 << len(bits),'half multiplicity')
    return profiles

def combine(r,n,L,R):
    """Return a histogram of all scores and the set of all maximizing codes."""
    d = n-r
    cross = cells(r,n,n//2-1)
    require(len(cross)==d-1,'crossing gap')
    def compatible(x,y):
        for a,b in zip(x,y):
            for j in range(0,2*d,2):
                if ((a>>j)&3) + ((b>>j)&3) < 3:
                    return False
        return True

    # Pack one lane per right profile. Even the final count is <= 2^14.
    lanes = Struct('<' + str(len(R)) + 'H')
    weights = Counter()
    for i,profile in enumerate(R):
        for y,num in profile:
            weights[y] += num << (16*i)
    left_types = {x for profile in L for x,num in profile}
    hist = Counter()
    best = -1
    winners = set()
    for bridge in range(1 << len(cross)):
        code = sum(1<<b for k,(i,b) in enumerate(cross) if (bridge>>k)&1)
        # A row sign on the right changes both factors in every internal
        # ratio, but can reverse the first sign. Swap the two counts for
        # each affected split. Swapping on the left has the same effect.
        swap = sum(3 << (2*(d-1-k)) for k in range(d)
                   if (bridge & ((1<<k)-1)).bit_count() % 2)
        def change(pair):
            a,b = pair
            z = (a^b) & swap
            return a^z,b^z
        units = {x:sum(w for y,w in weights.items() if compatible(change(x),y))
                 for x in left_types}
        for profile,left_codes in L.items():
            packed = sum(num*units[x] for x,num in profile)
            scores = lanes.unpack(packed.to_bytes(lanes.size,'little'))
            for value,right_codes in zip(scores,R.values()):
                hist[value] += len(left_codes)*len(right_codes)
                if value >= best:
                    if value > best:
                        best = value
                        winners.clear()
                    winners.update(a | b | code for a in left_codes for b in right_codes)
    return hist,winners

def check_case(r,n):
    L,R = half_profiles(r,n,False),half_profiles(r,n,True)
    hist,winners = combine(r,n,L,R)
    total = 1 << ((r-1)*(n-r-1))
    require(sum(hist.values()) == total and all(0<=v<=2**n and v%2==0 for v in hist),
            'invalid distribution')
    require(max(hist) == CASES[r,n], 'maximum')
    allcells = [(j,b) for j in range(n-1) for i,b in cells(r,n,j)]
    constant = {sum(((mask>>(j-1))&1)<<b for j,b in allcells)
                for mask in range(1 << (n-3))}
    require(winners == constant and len(winners) == hist[max(hist)] == 1 << (n-3),
            'maximizer set')
    print(f'PASS ({r},{n}) boards={total} profiles={len(L)}x{len(R)} '
          f'bins={len(hist)} top={sorted(hist.items())[-3:]}',file=sys.stderr,flush=True)
    return hist

if __name__ == '__main__':
    print('rank,elements,good_reorientations,labeled_boards')
    for r,n in CASES:
        if '--quick' in sys.argv and (r,n) in {(8,13),(9,14),(10,14)}:
            continue
        hist = check_case(r,n)
        for v in sorted(hist):
            print(r,n,v,hist[v],sep=',')
        sys.stdout.flush()
