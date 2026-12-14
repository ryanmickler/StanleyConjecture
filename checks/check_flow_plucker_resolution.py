#!/usr/bin/env python3
"""Exact flow calculation of the minimal Betti characters for three corners.

Checks notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md,
§§6-7, for the three corners T = ((2,1),(2,1);(3,2,1)), where the union
tangent cone is the affine Plücker cone of Gr(3,6) times two free
translations (§6 and ambient_theorem.md, §6). The same computation is the
flow side of the comparison in plucker_resolution.md, §5, which
check_gr36_schreyer.py --flows repeats.

Statements, in the steps of one_vertex_resolution.md, §7.

1. It enumerates the 328 feasible margins, in 34 orbits under independent
   permutations of rows and columns, and the 26,732 projected flows. It
   checks that the flow Tor vanishes at every excluded margin, up to
   permutations, transposition and splitting an edge (check_outside).
2. It computes the Tor of the conormal variety from the decorated flows,
   then the upper bounds from the six Plücker labels and the two matrix
   groups, and excludes the two ambiguous characters by (14).
3. It reads the remaining characters from the Euler sum. The resulting
   minimal Betti characters agree, in every homological degree and weight,
   with the Schur functors listed by Gruson, Sam and Weyman, "Moduli of
   Abelian varieties, Vinberg θ-groups, and free resolutions",
   arXiv:1203.2575v2, §6.3, pp. 30-31, before Remark 6.11 (the table
   SHAPES below).
4. With the two linear equations of weights q and u it checks that the
   14,016 generators of the resolution of the union tangent cone give the
   same shifted Euler polynomial, with 865 terms, as the 26,732 projected
   flows, which is (12).

The six-dimensional character lattice is stored as (power of β, six row and
column margins), with the two margin totals equal. Ranks are computed over
ℚ with integer arithmetic.

Command, from the repository root:

    python3 -B checks/check_flow_plucker_resolution.py

The script takes no options. It uses the Python 3 standard library and
imports check_flow_tangent_cone.py from the same directory. On
14 December 2026 it took five seconds.

Expected output:

    Margins, orbits, projected flows: 328 34 26732
    Excluded with parts <=3, one side exceeding 3: 14 53
    After intersecting the six-label bounds: [1, 35, 142, 303, 735, 1092, 735, 303, 142, 35, 1]
    Conormal flows 293736 [132, 1363, 6537, 19279, 39090, 57556, 63219, 52338, 32610, 15111, 5089, 1203, 190, 18, 1]
    Conormal Tor 2176 [1, 27, 108, 328, 624, 624, 328, 108, 27, 1]
    Circular flows 588496 [133, 1505, 7945, 25936, 58579, 96898, 120985, 115677, 84993, 47731, 20201, 6292, 1393, 208, 19, 1]
    After conormal cancellations 5376 [2, 38, 180, 556, 1162, 1500, 1162, 556, 180, 38, 2]
    Plücker Tor 3504 [1, 35, 140, 301, 735, 1080, 735, 301, 140, 35, 1]
    Conormal pairs 145780 [(0, 131), (1, 1205), (2, 5224), (3, 13727), (4, 24739), (5, 32193), (6, 30698), (7, 21532), (8, 11051), (9, 4059), (10, 1030), (11, 173), (12, 17), (13, 1)]
    Remaining pairs 936 [(0, 1), (1, 2), (2, 38), (3, 217), (4, 210), (5, 210), (6, 217), (7, 38), (8, 2), (9, 1)]
    Nonzero Euler coefficients: 1432
    Projected flows 26732 margins 328
    Union tangent cone Tor 14016 [1, 37, 211, 616, 1477, 2851, 3630, 2851, 1477, 616, 211, 37, 1]
    Shifted Euler character matches the edge sum: 865 terms
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod

import check_flow_tangent_cone as ambient


def add(target, i, value):
    target[i] = target.get(i, 0) + value
    if not target[i]:
        del target[i]


def rational_rank(columns):
    """Exact sparse elimination. Normalize integral columns to primitive ones."""
    pivots = {}
    for column in columns:
        v = dict(column)
        while v:
            pivot = min(v)
            if pivot not in pivots:
                pivots[pivot] = v
                break
            p = pivots[pivot]
            a, b = v[pivot], p[pivot]
            if b != 1:
                v = {i: b*c for i, c in v.items()}
            for i, c in p.items():
                add(v, i, -a*c)
            if v:
                d = gcd(*v.values())
                if d > 1:
                    v = {i: c//d for i, c in v.items()}
    return len(pivots)


def margin(mask):
    return (tuple(sum(e//3 == i for e in mask) for i in range(3))
            + tuple(sum(e % 3 == i for e in mask) for i in range(3)))


MASKS = [(s, margin(s)) for k in range(10) for s in combinations(range(9), k)]
MARGINS = {m for _, m in MASKS}
ONES = (1,)*6


def orbit(m):
    return tuple(sorted(m[:3]))+tuple(sorted(m[3:]))


def supports(m):
    """For fixed total m the mask fixes both boundary vectors."""
    return {s: tuple(i for i, (a, b) in enumerate(zip(w, m)) if a < b)
            for s, w in MASKS if all(a <= b for a, b in zip(w, m))}


def delta(seq):
    for i in range(len(seq)):
        yield (-1)**i, seq[:i]+seq[i+1:]


def flow_tor(live, p):
    """Tor of the rank-(1,2) conormal ring at one total margin and form degree.

    For p <= 2 use the augmented Euler complex on the six endpoints.
    For p >= 3 take the kernel of contraction. In the latter case use
    contraction of (first, *subset) as the basis for horizontal forms.
    """
    dims = Counter()
    maps = defaultdict(dict)
    for s, h in live.items():
        for j in (range(p+1) if p < 3 else [p]):
            degree = len(s)+5-2*p+j
            for t in combinations(h if p < 3 else h[1:], j):
                dims[degree] += 1
                col = {}
                if p < 3:
                    for sign, f in delta(t):
                        add(col, (s, f), (-1)**len(s)*sign)
                for sign, a in delta(s):
                    if p < 3:
                        add(col, (a, t), sign)
                    else:
                        first = live[a][0]
                        for coeff, f in delta((h[0],)+t):
                            if first not in f:
                                add(col, (a, f), sign*coeff)
                maps[degree][s, t] = col
    rank = {}
    for i, d in list(maps.items()):
        for v in d.values():
            w = {}
            for j, c in v.items():
                for k, b in maps[i-1][j].items():
                    add(w, k, c*b)
            assert not w
        rank[i] = rational_rank(d.values())
    result = Counter({i: a-rank.get(i, 0)-rank.get(i+1, 0) for i, a in dims.items()})
    assert all(v >= 0 for v in result.values())
    return +result


def weight(b, m):
    """Record the exponent of beta first."""
    assert sum(m[:3]) == sum(m[3:])
    return (b,)+tuple(m)


def tensor(a, b):
    return tuple(x+y for x, y in zip(a, b))


def degree(w):
    return 2*w[0]+sum(w[1:4])


V = weight(2, (-1,)*6)
DET_B = weight(3, (-1,)*6)


def flow_modules():
    """The conormal resolution, including the three exceptional generators."""
    raw, minimal = Counter(), Counter()
    count = 0
    solved = {}
    for m in sorted(MARGINS):
        live = supports(m)
        count += len(live)
        if orbit(m) not in solved:
            solved[orbit(m)] = [flow_tor(supports(orbit(m)), p) for p in range(6)]
        for p in range(6):
            w = weight(5-p, tuple(x-1 for x in m))
            for s, h in live.items():
                if h:
                    raw[len(s)+5-p, w] += comb(len(h)-1, p)
                elif p <= 2:
                    raw[len(s)+5-2*p, w] += 1
            for i, d in solved[orbit(m)][p].items():
                minimal[i, w] += d
    assert count == 26732 and len(MARGINS) == 328 and len(solved) == 34
    print("Margins, orbits, projected flows:", len(MARGINS), len(solved), count)
    return +raw, +minimal


def check_outside():
    """All excluded margins up to permutations, transposition and a split edge.

    If both sides have a part >3 there is a contracting homotopy toggling
    the edge joining these two endpoints. Otherwise one side has total <=9.
    """
    count = Counter()
    for r in combinations_with_replacement(range(10), 3):
        for c in combinations_with_replacement(range(4), 3):
            if sum(r) != sum(c) or r+c in MARGINS:
                continue
            live = supports(r+c)
            for p in range(6):
                assert not flow_tor(live, p), (r, c, p)
            count[r[-1] <= 3] += 1
    assert count == {True: 14, False: 53}
    print("Excluded with parts <=3, one side exceeding 3:", count[True], count[False])


def cone(F):
    """Both cones before unit cancellations. The VY copy has no shift in homology."""
    out = F.copy()
    for (i, w), d in F.items():
        out[i+1, tensor(w, V)] += d
    for s, m in MASKS:
        v = tensor(V, weight(0, m))
        out[len(s), v] += 1
        out[len(s)+1, tensor(v, DET_B)] += 1
    return out


def ranks(F):
    c = Counter()
    for (i, _), d in F.items():
        c[i] += d
    return [c[i] for i in range(max(c)+1)]


def euler(F):
    c = {}
    for (i, w), d in F.items():
        add(c, w, (-1)**i*d)
    return c


def label(w):
    """Invert the character change to give the content of a Plücker weight."""
    d = degree(w)
    k = -w[0]
    m = tuple(k+d-x for x in w[4:])+tuple(x-k for x in w[1:4])
    assert sum(m) == 3*d
    return m


def weyl_bound(table):
    """Intersect upper bounds over permutations of the six Plücker labels."""
    limits = {}
    occ = Counter()
    for (i, w), d in table.items():
        key = (i, tuple(sorted(label(w))))
        occ[key] += 1
        limits[key] = min(limits.get(key, d), d)
    for key in limits:
        sizes = Counter(key[1]).values()
        if occ[key]*prod(factorial(j) for j in sizes) != factorial(6):
            limits[key] = 0
    return +Counter({(i, w): limits[i, tuple(sorted(label(w)))] for i, w in table})


def det_multiplicity(table, i, b):
    """Coefficient of beta^b in homological degree i as a GL3 x GL3 character."""
    def alternants():
        for a in permutations(range(3)):
            sign = (-1)**sum(a[i] > a[j] for i, j in combinations(range(3), 2))
            yield sign, tuple(j-a[j] for j in range(3))
    return sum(a*b1*table[i, weight(b, m+n)]
               for a, m in alternants() for b1, n in alternants())


def predict(table):
    """Deduce the minimal character from the equivariant upper bound and Euler sum."""
    upper = weyl_bound(table)
    print("After intersecting the six-label bounds:", ranks(upper))
    indices = defaultdict(set)
    for i, w in upper:
        indices[w].add(i)
    ambiguous = {w: v for w, v in indices.items() if len(v) > 1}
    assert ambiguous == {weight(2, (0,)*6): {2, 3}, weight(5, (0,)*6): {7, 8}}
    for i, b in [(2, 2), (8, 5)]:
        assert not any(j == i and degree(w) == 2*b and w != weight(b, (0,)*6)
                       for (j, w) in upper)
        assert det_multiplicity(table, i, b) == 0
        indices[weight(b, (0,)*6)].remove(i)
    answer = Counter()
    for w, coefficient in euler(table).items():
        i, = indices[w]
        assert 0 < (-1)**i*coefficient <= upper[i, w]
        answer[i, w] = (-1)**i*coefficient
    return answer


# Gruson, Sam and Weyman, arXiv:1203.2575v2, pp. 30-31, before Remark 6.11.
SHAPES = [
    [()],
    [(2, 1, 1, 1, 1)],
    [(2, 2, 2, 2, 1), (3, 2, 1, 1, 1, 1)],
    [(3, 3, 2, 2, 1, 1), (3, 3, 3, 3, 3), (5, 2, 2, 2, 2, 2)],
    [(4, 4, 4, 2, 2, 2), (4, 4, 3, 3, 3, 1), (5, 3, 3, 3, 2, 2)],
    [(5, 4, 4, 3, 3, 2)]*2,
]


@cache
def contents(shape):
    """Schur weights by successively removing horizontal strips."""
    if len(shape) == 1:
        return Counter({shape: 1})
    counts = Counter()
    for mu in product(*(range(b, a+1) for a, b in zip(shape, shape[1:]))):
        last = sum(shape)-sum(mu)
        for m, c in contents(mu).items():
            counts[m+(last,)] += c
    return counts


def plucker():
    """Give Plücker 123 weight U = D/beta and its swaps weights Z_i X_j."""
    table = Counter()
    for i, shapes in enumerate(SHAPES):
        for shape in shapes:
            shape = shape+(0,)*(6-len(shape))
            dual = tuple(7-x for x in shape[::-1])
            if i == 5:
                assert dual == shape
            for index, part in ([(i, shape), (10-i, dual)] if i < 5 else [(i, shape)]):
                assert sum(part) % 3 == 0
                d = sum(part)//3
                for m, c in contents(part).items():
                    k = d-sum(m[3:])
                    w = weight(-k, tuple(k+x for x in m[3:])+tuple(k+d-x for x in m[:3]))
                    assert degree(w) == d and label(w) == m
                    table[index, w] += c
    assert ranks(table) == [1, 35, 140, 301, 735, 1080, 735, 301, 140, 35, 1]
    return table


def adjacent_pairs(source, target):
    """Count contractible pairs by weight and the lower homological degree."""
    out = Counter()
    length = max(len(ranks(source)), len(ranks(target)))
    for w in {w for _, w in source} | {w for _, w in target}:
        carry = 0
        for i in range(length):
            carry = source[i, w]-target[i, w]-carry
            assert carry >= 0, (i, w, carry)
            out[i] += carry
        assert not carry
    return +out


def corner_tor(table):
    """Include the two linear equations of weights q,u in the actual ambient space."""
    out = Counter()
    for (i, w), c in table.items():
        b, r, s = w[0], w[1:4], w[4:]
        # beta=q*u and M_ij=q*w_i/w_j. Keep the three cell weights separate.
        for x, y in product(range(2), repeat=2):
            z = (b+sum(r)+x, b+y)+tuple(a-d for a, d in zip(r, s))
            out[i+x+y, z] += c
    return out


def main():
    raw, minimal = flow_modules()
    check_outside()
    full, reduced = cone(raw), cone(minimal)
    g = predict(reduced)
    assert g == plucker()
    assert euler(raw) == euler(minimal)
    assert euler(full) == euler(reduced) == euler(g)
    for label, table in [("Conormal flows", raw), ("Conormal Tor", minimal),
                         ("Circular flows", full), ("After conormal cancellations", reduced),
                         ("Plücker Tor", g)]:
        print(label, sum(table.values()), ranks(table))
    for label, source, target in [("Conormal", raw, minimal), ("Remaining", reduced, g)]:
        pairs = adjacent_pairs(source, target)
        print(label, "pairs", sum(pairs.values()), sorted(pairs.items()))
    print("Nonzero Euler coefficients:", len(euler(g)))
    tc = corner_tor(g)
    assert ambient.shift(euler(tc), (1, -6, 0, 0, 0)) == ambient.direct_sum()
    print("Union tangent cone Tor", sum(tc.values()), ranks(tc))
    print("Shifted Euler character matches the edge sum:", len(euler(tc)), "terms")


if __name__ == "__main__":
    main()
