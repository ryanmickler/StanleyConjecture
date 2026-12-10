"""Symmetry of the function S(x, y) behind the kernel identity, Macdonald VI (3.12) for r = 1.

S(x, y) = sum_i A_i(x; t) * prod_j (1 - x_i y_j) / (1 - t x_i y_j),
A_i(x; t) = prod_{j != i} (t x_i - x_j) / (x_i - x_j)   (Macdonald VI (3.5)).

Claim: S(x, y) = S(y, x) as rational functions of x_1..x_n, y_1..y_n, t.
Exact check in SymPy for n = 2, 3 (default) or up to MAXN. Exits non-zero on failure.

Run: python3 kernel_symmetry.py [MAXN]
"""
import sys

import sympy as sp

MAXN = int(sys.argv[1]) if len(sys.argv) > 1 else 3
t = sp.Symbol('t')


def S(x, y, n):
    total = 0
    for i in range(n):
        A = sp.Mul(*[(t * x[i] - x[j]) / (x[i] - x[j]) for j in range(n) if j != i])
        total += A * sp.Mul(*[(1 - x[i] * y[j]) / (1 - t * x[i] * y[j]) for j in range(n)])
    return total


ok = True
for n in range(1, MAXN + 1):
    x = sp.symbols(f'x0:{n}')
    y = sp.symbols(f'y0:{n}')
    diff = sp.cancel(sp.together(S(x, y, n) - S(y, x, n)))
    passed = diff == 0
    ok = ok and passed
    print(f"n = {n}: {'PASS' if passed else 'FAIL'}")
    # the check can fail: dropping the factor t in A_i breaks the symmetry
    if n >= 2:
        def S_bad(x, y):
            tot = 0
            for i in range(n):
                A = sp.Mul(*[(x[i] - t * x[j]) / (x[i] - x[j]) for j in range(n) if j != i])
                tot += A * sp.Mul(*[(1 - x[i] * y[j]) / (1 - t * x[i] * y[j]) for j in range(n)])
            return tot
        bad = sp.cancel(sp.together(S_bad(x, y) - S_bad(y, x))) == 0
        print(f"n = {n}: altered A_i (x_i - t x_j) {'is symmetric (check too weak)' if bad else 'fails, as it should'}")
        ok = ok and not bad

sys.exit(0 if ok else 1)
