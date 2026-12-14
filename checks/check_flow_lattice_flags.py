#!/usr/bin/env python3
"""Exact checks of the lattice flag argument.

Checks notes/inprogress/macdonald_flow_polytope/lattice_flags.md, §7, which
records the statements and counts below. These are checks of characters.
The proof that they are the actual normal characters uses smoothness, as
in §6 of that note.

Statements and ranges of inputs.

1. sweep(SIZE) runs over every skew pair (ν, λ) with ν nonempty, ν ≠ λ and
   |λ| ≤ SIZE. Shapes are lists of column lengths. The first input μ has
   one cell from each occupied row of λ/ν followed by the sorted overlaps
   of adjacent columns (input_shape, §5). The script asserts that the
   Littlewood-Richardson coefficient of (μ, ν; λ) is one, computing it by
   expanding the dual Jacobi-Trudi determinant with vertical Pieri. It
   compares the single selection path with (5) and (7), allowing only
   exact inversion of binomials. It computes I from the simultaneous
   centralizer equations on the skew cells and U from the two subspace
   tests, checks the pairing on G, and verifies (8)-(9) and the Lagrangian
   identity. In the cyclic cases it compares the normal representation
   with the linear graph calculation.
2. check_square_flags(templates) treats T = ((2,2),(2);(2,2,2)), before
   restriction to the physical point. It expands the fixed-flag terms (2)
   in x = X_0/X_1 at zero, keeping the two degrees in the Z_i separately,
   and restores the four input coefficients of μ = (2,2) from (13) in the
   note bdd_kernel_flows.md, §5, on the unpushed branch
   codex/bdd-circular-lattice (commit fd31fdf). It compares the result with
   each of the 85 Laurent polynomials, one for each pair of through
   margins, that check_flow_tangent_cone.check_square obtains by exact
   division from 194,878 flows in 4,624 fibres. It also checks one degree
   above the degree bound for every word and sink margin in the test.

Weights are exponents of q and u. A product is recorded by its sign, an
exponent vector and the multiplicities of the factors 1-w, for one chosen
orientation of each w.

Command, from the repository root:

    python3 -B checks/check_flow_lattice_flags.py --size 13

The default SIZE is 13. The script uses the Python 3 standard library and
imports check_flow_tangent_cone.py from the same directory. On
14 December 2026 the command took 12 seconds.

Expected output. The first line is

    Overlap shapes {'pairs': 14316, 'mixed padding': 1881, 'capacity at least two': 2609}

Here 'mixed padding' counts the pairs with nonempty G. The next eight lines
are printed by check_flow_tangent_cone.check_square, from "Square (1+z)
times single-unit path weights" to "Square Laurent identity verified"; see
that module. The last line is

    Flag characters equal edge weights at all 85 square margins
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import comb

import check_flow_tangent_cone as cone
from check_flow_tangent_cone import (
    cells, partitions, subshapes, centralizer, sub, add, tri, neg, combine, dual, shift,
)


Q, U, BETA, ZERO = (1, 0), (0, 1), (1, 1), (0, 0)


def partner(weights):
    return shift(dual(weights), BETA)


def minus(a, b):
    assert b <= a
    return a-b


def hooks(shape):
    """Upper and lower tangent weights at every cell."""
    for i, j in cells(shape):
        arm = sum(height > j for height in shape[i+1:])
        leg = shape[i]-1-j
        yield i, (arm+1, -leg), (-arm, leg+1)


def tangent(shape):
    return Counter(w for _, a, b in hooks(shape) for w in (a, b))


def lr(V, L, mu):
    """Dual Jacobi-Trudi determinant using vertical Pieri in each row."""
    n = len(mu)

    @cache
    def expand(mask, current):
        i = mask.bit_count()
        if i == n:
            return int(current == L)
        total = 0
        for j in range(n):
            if mask & (1 << j):
                continue
            d = mu[i]-i+j
            if d < 0:
                continue
            sign = (-1)**(mask >> j).bit_count()
            # A vertical strip interlaces the old column lengths.
            bounds = (L[0],)+current[:-1]
            new = list(current)

            def extend(b, left):
                if not left:
                    return expand(mask | (1 << j), tuple(new))
                if b == len(new):
                    return 0
                ans = 0
                for v in range(current[b], min(L[b], bounds[b], current[b]+left)+1):
                    new[b] = v
                    ans += extend(b+1, left-v+current[b])
                new[b] = current[b]
                return ans

            total += sign*extend(0, d)
        return total
    return expand(0, V)


def input_shape(V, L):
    """One cell from each occupied row, then the sorted adjacent overlaps."""
    o = (0,)+tuple(max(0, L[i]-V[i-1]) for i in range(1, len(L)))
    m = len({r for i, r in cells(L)-cells(V)})
    h = (m,)+tuple(sorted(filter(bool, o), reverse=True))
    assert sum(h) == sum(L)-sum(V)
    return o, h


def check_weights(V, L, mu, o):
    active = [i for i in range(len(L)) if L[i] > V[i]]
    n = len(active)
    s = max(o)
    D, O, J, H, G, R = (Counter() for _ in range(6))
    skew = cells(L)-cells(V)
    for i, j in product(active, repeat=2):
        f = min(L[i]-V[i], L[j]-V[j])
        for p in range(max(f, s)):
            w = (1+i-j, 1+V[i]-L[j]+p)
            if p < f:
                H[w] += 1
                # Check directly on the images of every vector in the y-chain.
                graph = [((i, V[i]+b), (j, L[j]-1-p+b)) for b in range(p+1)]
                kills = all(add(x, Q) in skew for x, y in graph)
                inside = all(sub(y, Q) in skew for x, y in graph)
                if kills or inside:
                    R[w] += 1
            if p < s:
                D[w] += 1
                if p >= f:
                    J[w] += 1
                if p < max(o[i+1] if i+1 < len(o) else 0, o[j]):
                    O[w] += 1
                    if p >= f:
                        G[w] += 1
    assert G == partner(G)
    assert R+G == O
    assert H == shift(centralizer(skew, (U,)), Q)
    E = centralizer(skew, (Q, U))
    I = minus(shift(H, neg(Q)), E)
    assert I <= R
    chosen = Counter(b if i == 0 else a for i, a, b in hooks(mu))
    conormal = minus(D, O)+partner(O)
    jet_normals = conormal+chosen
    assert sum(jet_normals.values()) == n*n*s+len(skew)
    assert not jet_normals[ZERO]

    # Restore the original Hilbert ambient using the mixed hook character.
    M = Counter()
    for i, j in cells(L):
        M[1+sum(v > j for v in L[i+1:]), j+1-V[i]] += 1
    for i, j in cells(V):
        M[-sum(v > j for v in V[i+1:]), L[i]-j] += 1
    C = minus(M, partner(E))
    P = minus(H, minus(D, J))
    ambient = tangent(mu)+tangent(V)+tangent(L)
    normal = C+minus(H, R)+partner(minus(R, I))+chosen
    assert normal+partner(normal) == ambient
    assert normal+J+partner(I) == jet_normals+C+P
    # In the cyclic case compare against the independent linear graph.
    if len([x for x in skew if sub(x, Q) not in skew and sub(x, U) not in skew]) == 1:
        assert normal == C+tangent(mu)
    return conormal, jet_normals, bool(G)


class Euler:
    """Exact identity test using only inversion of binomials."""

    def __init__(self):
        self.sign = 1
        self.monomial = ZERO
        self.binomials = Counter()

    def factor(self, w, val=1):
        assert w != ZERO
        if w < ZERO:
            w = neg(w)
            self.sign *= -1
            self.monomial = sub(self.monomial, tuple(val*x for x in w))
        self.binomials[w] += val

    def same(self, w, base, parity=0):
        rhs = Euler()
        rhs.sign = (-1)**parity
        rhs.monomial = base
        for v in w.elements():
            rhs.factor(v)
        assert self.sign == rhs.sign and self.monomial == rhs.monomial
        assert self.binomials == rhs.binomials


def check_path(V, L, mu, o, conormal, normals):
    """Evaluate the contributing path by difference operators in physical weights."""
    active = [j for j in range(len(L)) if L[j] > V[j]]
    n, s, k = len(active), max(o), sum(mu)
    path = Euler()
    pos = {j: neg((j, L[j])) for j in active}
    count = 0
    for p in range(s):
        selected = {j for j in active if p < o[j]}
        count += comb(len(selected), 2)
        for j in selected:
            for l in set(active)-selected:
                ratio = sub(pos[j], pos[l])
                path.factor(add(BETA, ratio))
                path.factor(ratio, -1)
        for j in selected:
            pos[j] = add(pos[j], U)
    path.monomial = add(path.monomial, (count, count))
    for i, j, p in product(active, active, range(s)):
        w = (1+i-j, 1+V[i]-L[j]+p)
        path.factor(sub(w, BETA) if p < o[j] else w)
    r = k-mu[0]
    path.same(conormal, (count, comb(r, 2)-k*r), r)
    # Reversed hooks of the first column times the conjugate tail.
    for i, top, bot in hooks(mu):
        path.factor(neg(bot) if i == 0 else top)
        path.sign *= -1
    arms = sum(a[0]-1 for _, a, b in hooks(mu))
    path.same(normals, (arms, -tri(k)))


def sweep(size):
    stats = Counter()
    for k in range(1, size+1):
        for L in partitions(k, k):
            for V in subshapes(L, k):
                if V == L or not any(V):
                    continue
                o, mu = input_shape(V, L)
                assert lr(V, L, mu) == 1
                conormal, normals, mixed = check_weights(V, L, mu, o)
                check_path(V, L, mu, o, conormal, normals)
                stats["pairs"] += 1
                stats["mixed padding"] += mixed
                stats["capacity at least two"] += max(o) >= 2
    print("Overlap shapes", dict(stats))


def check_square_flags(templates):
    """Independently assemble every routing coefficient from the flag charts.

    Expand in x = X_0/X_1 at zero with X_1 = 1. At fixed Z margins the
    result is a polynomial in x. Test the desired coefficients and the
    vanishing just outside its degree bound. Keep both q and u formal.
    """
    from check_flow_tangent_cone import ONE, Z, Q, T, ZERO, mon, mul, times, euler
    eta = euler(Z)

    @cache
    def row(a, b, r, x):
        # [Z_i^r x^x] of the vector bundle factors for final counts a,b.
        def one_column(d, total):
            if total == 0:
                return ONE
            if d == 0 or total < 0:
                return Counter()
            if d == 1:
                return eta
            assert d == 2
            return combine(*((1, shift(mul(eta, eta), mon(0, p))) for p in range(1, total)),
                           (1, eta), (1, shift(eta, mon(0, total))))
        return mul(one_column(a, x), one_column(b, r-x))

    @cache
    def base(word, x):
        # Incremental cotangent weights for the tower of projective lines.
        # Selecting both columns takes a point as base. There is then
        # one scalar beta in the normalization of e_2.
        if word == (2,):
            return shift(ONE, neg(Z)) if not x else Counter()
        k = len(word)
        assert all(d == 1 for d in word)
        out = {(0, 0, 0): ONE}
        for _ in range(k):
            new = {}
            for (a, b, h), w in out.items():
                for j in (0, 1):
                    for p in range(x-h+1):
                        # Ω(c/x) = z - η sum (x/c)^p for p >= 1.
                        term = (shift(ONE, Z) if j == 0 else ONE) if p == 0 else \
                            shift(eta, mon(0, (a-b)*p))
                        key = (a+(j == 0), b+(j == 1), h+p)
                        new[key] = combine((1, new.get(key, {})),
                                           (-1 if p and j == 0 else 1, mul(w, term)))
            out = new
        return {(a, b): shift(w, mon(k, k)) for (a, b, h), w in out.items() if h == x}

    @cache
    def coefficient(word, r, power):
        summands = []
        for p in range(power+1):
            data = base(word, p)
            if word == (2,):
                data = {(1, 1): data}
            for (a, b), w in data.items():
                for j in range(power-p+1):
                    summands.append((1, times(w, row(a, b, r[0], j),
                                                 row(a, b, r[1], power-p-j))))
        return combine(*summands)

    # Input coefficients of mu = (2,2) from (13) in the note bdd_kernel_flows.md,
    # section 5, on the unpushed branch codex/bdd-circular-lattice (commit
    # fd31fdf), each multiplied by the common input scalar q-1.
    qt, qt2 = euler(mon(1, -1)), euler(mon(1, -2))
    coeffs = {
        (1, 1): (1, times(euler(Q), qt, qt, qt2)),
        (2,): (-1, times(euler(Q), euler(T), Counter([ZERO, Q]), qt, qt2)),
        (1,): (-1, times(euler(Q), euler(Q), Counter([ZERO, T]), qt2, euler(mon(0, -2)))),
        (): (1, times(euler(Q), euler(T), euler(mon(0, -4)), Counter({Q: -1, T: 1}))),
    }
    for (r, c), expected in templates.items():
        assert sum(r) == sum(c)
        weight = combine(*((sign, mul(poly, coefficient(word, r, c[0])))
                           for word, (sign, poly) in coeffs.items()))
        assert weight == expected, (r, c)
    for r in {r for r, c in templates}:
        for word in coeffs:
            assert not coefficient(word, r, sum(r)+1)
    print("Flag characters equal edge weights at all", len(templates), "square margins")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=13)
    args = parser.parse_args()
    sweep(args.size)
    check_square_flags(cone.check_square())
