"""Reproduce every square of the interactive rank-9 example. Python 3.10+."""
from itertools import combinations
import csv
import sys

R, N = 9, 14

def score(cell):
    # Realize the chosen board bit by a southeast rectangle of negative
    # matrix entries. Its only nonzero adjacent square parity is at cell.
    i,j = cell
    circuits = []
    for support in combinations(range(N),R+1):
        mask = sum(1<<x for x in support)
        neg = 0
        for t,v in enumerate(support):
            basis = support[:t]+support[t+1:]
            if (t+sum(a>i and b>j for a,b in enumerate(basis)))%2:
                neg |= 1<<v
        circuits.append((mask,neg))
    return sum(all(3<=((word^neg)&mask).bit_count()<=R-2 for mask,neg in circuits)
               for word in range(1<<N))

def main():
    best=score((R,N))
    w=csv.writer(sys.stdout,lineterminator='\n')
    w.writerow(['row','column','score','loss'])
    for i in range(R-1):
        for j in range(i+1,i+N-R):
            s=score((i,j))
            w.writerow([i,j,s,best-s])
if __name__=='__main__':
    main()
