#!/usr/bin/env python3
"""Review 03 (Claude): Theorem C checked as SETS by explicit circuits.

Independent of the five-entry state recurrence, of every upper bound and of
both of Astra's programs: lomset.c (my lomcount.c from the Review 01 brief,
with one changed output line) evaluates every circuit of every labelled board
from its sign matrix and lists each board whose count is >= T = c - delta,
with that count. This script builds, from the WORDING of Theorem A and
Theorem C alone, the predicted dictionary
    {board code: c} for the 2^(n-3) column-constant boards,
    {board code: c - delta} for the two one-exception families,
and requires the listed dictionary to equal it exactly.

Board code: bit b <-> active cell (i, j) in the order i = 0..r-2, then
j = i+1..i+w (as in lomcount.c), w = n - r - 1; bit set = board bit 1.

Usage: python3 -I claude_theoremC_sets.py LOMSET_EXE [r,n ...]
"""
import os, subprocess, sys, tempfile, time

SIZES = [(6, 9), (6, 10), (6, 11), (6, 12), (7, 10), (7, 11), (7, 12),
         (8, 11), (8, 12), (9, 12), (9, 13), (10, 13), (11, 14), (12, 15)]


def delta(r):
    return 4 if r == 6 else (r - 3) * (r - 4)


def cells(r, n):
    w = n - r - 1
    return [(i, j) for i in range(r - 1) for j in range(i + 1, i + w + 1)]


def predicted(r, n, c):
    w = n - r - 1
    cl = cells(r, n)
    bit = {cell: 1 << b for b, cell in enumerate(cl)}
    gaps = sorted({j for _, j in cl})
    assert gaps == list(range(1, n - 2)), gaps          # n-3 nonempty columns
    exc = [(2, 3), (2, n - 5)] if r == 6 else [(0, w), (r - 2, r - 1)]
    for e in exc:
        col = [cell for cell in cl if cell[1] == e[1]]
        assert e in col and len(col) >= 2, (e, col)     # height >= 2
    pred = {}
    for colour in range(1 << len(gaps)):
        code = 0
        for k, g in enumerate(gaps):
            if (colour >> k) & 1:
                for cell in cl:
                    if cell[1] == g:
                        code |= bit[cell]
        for change, val in [(0, c)] + [(bit[e], c - delta(r)) for e in exc]:
            key = code ^ change
            assert key not in pred, 'two families meet'
            pred[key] = val
    return pred


def run(exe, r, n, d):
    out = os.path.join(d, f'ls_{r}_{n}')
    subprocess.run([exe, str(r), str(n), '2', '0', '0', '0', out + '_c'], check=True)
    c = int(dict(x.split('=') for x in open(out + '_c.sum').read().split())['c'])
    T = c - delta(r)
    bits = len(cells(r, n))
    subprocess.run([exe, str(r), str(n), '2', '0', str(1 << bits), str(T), out], check=True)
    summ = dict(x.split('=') for x in open(out + '.sum').read().split())
    got = {}
    for line in open(out + '.top'):
        a, b = line.split()
        assert int(a) not in got
        got[int(a)] = int(b)
    return c, T, bits, summ, got


def main():
    exe = os.path.abspath(sys.argv[1])
    sizes = [tuple(map(int, a.split(','))) for a in sys.argv[2:]] or SIZES
    ok = True
    print('r,n,bits,c,c-delta,boards>=T,at_c,at_c-delta,listed=predicted')
    with tempfile.TemporaryDirectory() as d:
        for r, n in sizes:
            t0 = time.time()
            c, T, bits, summ, got = run(exe, r, n, d)
            pred = predicted(r, n, c)
            same = got == pred
            ok &= same and summ['above_c'] == '0'
            at_c = sum(1 for v in got.values() if v == c)
            at_s = sum(1 for v in got.values() if v == T)
            print(f'{r},{n},{bits},{c},{T},{len(got)},{at_c},{at_s},{same}', flush=True)
            print(f'[{r},{n} {time.time() - t0:.0f} s]', file=sys.stderr, flush=True)
    print('RESULT ' + ('PASS' if ok else 'FAIL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
