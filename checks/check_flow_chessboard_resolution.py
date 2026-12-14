#!/usr/bin/env python3
"""Exact checks for the capacity-two tangent cone in three tall columns.

Checks notes/inprogress/macdonald_flow_polytope/chessboard_resolution.md,
§8, which records the statements below for §§4-6 of that note.

Statements.

1. hilbert_certificate (§4) substitutes the twenty linear forms
   L_i = Y_i - a_i X_(19-i), with the integers a_i in SCALARS, into the
   integral straightening quadrics Q_i(X) and their polarizations
   dQ_i(X)[Y], and computes
   the leading monomials of a standard basis in degree reverse
   lexicographic order modulo 32,003. The standard basis has 1,310
   elements, and the quotient has h-vector
   (1, 20, 140, 420, 602, 420, 140, 20, 1) and dimension 1,764. Only the
   resulting upper bound is used; it also holds in characteristic zero.
2. It builds the polynomial resolution of the Plücker cone with
   check_gr36_schreyer.py, cancels the unit pivots, builds the prolonged
   complex (7) and verifies every adjacent composition (§5). On the 91
   quadrics it reduces the 3,822 products by one variable over ℚ and
   extends the 280 prolonged linear syzygies to a basis of 560, checking
   each polynomial relation separately.
3. relative_boards (§6) computes the homology of the relative chessboard
   complexes in total degrees 1, 2 and 3, before and after lifting, and the
   later pivots found by polynomial reduction.

The variables are the twenty averages of Plücker variables (0 to 19), the
twenty velocities (20 to 39), σ (40) and c (41). All ranks and complexes
are computed over ℚ.

Command, from the repository root, with SageMath 10.9:

    sage -python -B checks/check_flow_chessboard_resolution.py

Options: --skip-section omits item 1, and then plain python3 suffices.
--dump FILE writes the prolonged matrices, the quadrics and the linear
syzygies to FILE as JSON; FILE must not exist. Only item 1 uses SageMath
(GF(32003) and Singular's std). The script imports check_gr36_schreyer.py
from the same directory and stops unless assertions are enabled. On
14 December 2026 the command took 67 seconds.

Expected output. The first line is

    Section over F_32003: 1310 basis elements, h = [1, 20, 140, 420, 602, 420, 140, 20, 1]

followed by the eighteen lines "d ..." and "Cancel in ..." printed by
check_gr36_schreyer.build and compress (see that module), and then

    Prolonged ranks [1, 70, 280, 602, 1470, 2160, 1470, 602, 280, 70, 2]
    Quadrics and linear syzygies: 91 560 including 280 prolonged syzygies
    Relative boards degree 1 42 blocks, homology {}
      lifted homology {} later pivots by source degree {}
    Relative boards degree 2 894 blocks, homology {1: 91}
      lifted homology {1: 91} later pivots by source degree {}
    Relative boards degree 3 12882 blocks, homology {1: 223, 2: 783}
      lifted homology {2: 560} later pivots by source degree {2: 223}
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb
from functools import cache

import check_gr36_schreyer as gr

# Variables: averages of the Plücker variables 0..19, velocities 20..39,
# sigma 40, c 41.
T = gr.TRIPLES
A = tuple(i for i, a in enumerate(T) if sum(j >= 3 for j in a) == 2)
SITE = {i: (next(j for j in T[i] if j < 3),
            next(j for j in range(3, 6) if j not in T[i])) for i in A}
SCALARS = (6767, 26430, 11311, 13276, 24753, 31101, 9283, 24030, 20654,
           26498, 16051, 31242, 9994, 15294, 28061, 12301, 1385, 20016, 23315, 2486)


def polar(f):
    """Differentiate a column of a matrix on the twenty averages."""
    d = {}
    for (i, m), v in f.items():
        for j, k in enumerate(m):
            gr.add(d, (i, tuple(sorted(m[:j]+m[j+1:]+(k+20,)))), v)
    return d


def hilbert_certificate():
    """An upper bound via leading terms on the complementary linear section."""
    from sage.all import GF, PolynomialRing, ZZ
    from sage.libs.singular.function import singular_function
    P = PolynomialRing(GF(32003), 'x', 20, order='degrevlex')
    x = P.gens()
    v = x+tuple(a*x[19-i] for i, a in enumerate(SCALARS))
    q = gr.quadratic_columns()
    forms = [sum(c*v[i]*v[j] for (_, (i, j)), c in f.items())
             for f in q+list(map(polar, q))]
    G = singular_function('std')(P.ideal(forms))
    leaders = P.ideal([f.lm() for f in G if f])
    t = PolynomialRing(ZZ, 't').gen()
    h = 1+10*t+20*t**2+10*t**3+t**4
    assert leaders.hilbert_series() == h**2
    hh = h**2+t
    assert hh(1) == 1765
    assert list((hh*(1-t)**21).list()[:4]) == [1, 0, -91, 560]
    print("Section over F_32003:", len(G), "basis elements, h =", (h**2).list())


def omega():
    f = {(0, (40, 41)): -1}
    for i, a in enumerate(T):
        assert set(a).isdisjoint(T[19-i])
        f[0, (i, 39-i)] = (-1)**(sum(a)-3)
    return f


def prolong(maps):
    """Construct the two columns per original generator, with one degree zero."""
    out = []
    for i, M in enumerate(maps):
        N = list(M)
        for f in M:
            df = polar(f)
            if i:
                df.update({(j+len(maps[i-1]), m): a for (j, m), a in f.items()})
            N.append(df)
        assert all(m for f in N for j, m in f)
        if i:
            assert all(not gr.apply(out[-1], f) for f in N)
        out.append(N)
    print("Prolonged ranks", [1]+list(map(len, out)), flush=True)
    return out


def pivot(v, base, track=None):
    """Reduce over Q. Optionally track the relation on the original columns."""
    while v:
        i = max(v)
        if i not in base:
            base[i] = (v, track)
            return False
        col, witness = base[i]
        a = Fraction(-v[i], col[i])
        for key, b in col.items():
            gr.add(v, key, a*b)
        if track is not None:
            for key, b in witness.items():
                gr.add(track, key, a*b)
    return True


def all_linear(prolonged):
    """Use the prolonged first maps and complete the linear syzygy basis."""
    first = prolonged[0] + [omega()] + [{(0, (i, 41)): 1} for i in range(20)]
    assert len(first) == 91
    base = {}
    assert all(not pivot(dict(f), base) for f in first)
    basis = {}
    linear = []
    for f in prolonged[1]:
        assert all(len(m) == 1 for i, m in f)
        assert not pivot(dict(f), basis)
        linear.append(f)
    rows = {}
    for i, f in enumerate(first):
        for j in range(42):
            v = {(0, gr.mul(m, (j,))): c for (_, m), c in f.items()}
            track = {(i, (j,)): 1}
            if pivot(v, rows, track) and not pivot(dict(track), basis):
                linear.append(track)
    assert len(linear) == len(first)*42-len(rows) == 560
    assert all(not gr.apply(first, f) for f in linear)
    print("Quadrics and linear syzygies:", len(first), len(linear),
          "including", len(prolonged[1]), "prolonged syzygies")
    return first, linear


@cache
def degree(m):
    """The Segre degree records the six endpoints and the other variables."""
    w = tuple(i for i in m if i not in SITE)
    counts = [0]*6
    for i in m:
        if i in SITE:
            for j in SITE[i]:
                counts[j] += 1
    return -len(w), w, tuple(counts)


def filtered_check(d, blocks, rels, totals):
    """Lift every face deletion to the actual ring and count later pivots."""
    bases = defaultdict(dict)
    lifted = Counter()
    cross = Counter()

    @cache
    def reduce_mon(m):
        # A polynomial may have an irreducible lead above another reducible
        # term. Keep that lead and continue division on the remaining terms.
        pivots = rels[len(m)]
        todo, result = {(degree(m), m): 1}, {}
        while todo:
            v = max(todo)
            if v not in pivots:
                result[v[1]] = todo.pop(v)
                continue
            relation, _ = pivots[v]
            a = Fraction(-todo[v], relation[v])
            for k, b in relation.items():
                gr.add(todo, k, a*b)
        return result

    for total in sorted(blocks):
        keep = set(blocks[total])
        for f, m in blocks[total].items():
            i = len(f)
            lifted[i] += 1
            boundary = {}
            for j, x in enumerate(f):
                rem = f[:j]+f[j+1:]
                for r, scalar in reduce_mon(gr.mul(m, (x,))).items():
                    label = degree(gr.mul(rem, r))
                    assert label <= total and blocks[label][rem] == r
                    gr.add(boundary, (label, rem), (-1)**j*scalar)
            # In these coordinates the cofactor signs factor by row and
            # column. Hence no extra sign is needed on the diagonal block.
            assert {k: c for (b, k), c in boundary.items() if b == total} == {
                f[:j]+f[j+1:]: (-1)**j for j in range(i) if f[:j]+f[j+1:] in keep}
            if not pivot(boundary, bases[i]):
                lifted[i] -= 1
                lifted[i-1] -= 1
                if max(boundary)[0] < total:
                    cross[i] += 1
    for i in range(d+1):
        assert totals[i]-lifted[i] == cross[i]+cross[i+1]
    assert +lifted == [None, {}, {1: 91}, {2: 560}][d]
    assert +cross == ({2: 223} if d == 3 else {})
    print("  lifted homology", dict(+lifted), "later pivots by source degree", dict(+cross))


def relative_boards(first):
    """Compute the relative chessboard page in total degrees 1..3.

    Break ties inside a Segre degree by the actual monomial. The minor
    relations force the quotient to have at most one survivor there.
    """
    def key(m):
        return degree(m), m

    limit = 3
    normal, rels = [], []
    for d in range(limit+1):
        pivots = {}
        if d >= 2:
            for x in combinations_with_replacement(range(42), d-2):
                for f in first:
                    pivot({key(gr.mul(m, x)): c for (_, m), c in f.items()}, pivots)
        good = {}
        for m in combinations_with_replacement(range(42), d):
            if key(m) not in pivots:
                deg = degree(m)
                assert deg not in good
                good[deg] = m
        normal.append(good)
        rels.append(pivots)
    assert list(map(len, normal)) == [1, 42, 812, 9982]
    for d in range(1, limit+1):
        # A face is the exterior set. Deleting a vertex with forbidden
        # residual degree gives zero in the relative chain complex.
        blocks = defaultdict(dict)
        for r in range(d+1):
            for f in combinations(range(42), r):
                for m in normal[d-r].values():
                    block = blocks[degree(gr.mul(f, m))]
                    assert f not in block
                    block[f] = m
        totals = Counter()
        for faces in blocks.values():
            keep = set(faces)
            assert len(keep) == len(faces)
            bases = defaultdict(dict)
            for f in faces:
                totals[len(f)] += 1
                boundary = {f[:j]+f[j+1:]: (-1)**j for j in range(len(f))
                            if f[:j]+f[j+1:] in keep}
                if not pivot(boundary, bases[len(f)]):
                    totals[len(f)] -= 1
                    totals[len(f)-1] -= 1
        assert all(x >= 0 for x in totals.values())
        assert sum((-1)**i*v for i, v in totals.items()) == [1, 0, -91, 560][d]
        print("Relative boards degree", d, len(blocks), "blocks, homology", dict(+totals))
        filtered_check(d, blocks, rels, totals)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--dump', help='new JSON file for polynomial columns over Q')
    parser.add_argument('--skip-section', action='store_true', help='skip the Sage certificate')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    if not args.skip_section:
        hilbert_certificate()
    bases, raw = gr.build()
    minimal, maps, _ = gr.compress(bases, raw)
    assert list(map(len, minimal)) == [1, 35, 140, 301, 735, 1080, 735, 301, 140, 35, 1]
    prolonged = prolong(maps)
    first, linear = all_linear(prolonged)
    relative_boards(first)
    if args.dump:
        import json
        def encode(M):
            return [[[i, m, a.numerator, a.denominator] for (i, m), a in f.items()] for f in M]
        with open(args.dump, 'x') as dest:
            json.dump(dict(triples=T, prolonged=list(map(encode, prolonged)),
                           quadrics=encode(first), linear=encode(linear)), dest)


if __name__ == '__main__':
    main()
