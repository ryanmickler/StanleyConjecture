#!/usr/bin/env python3
"""Exact checks of the ambient theorem and of its square example.

Notes checked, in notes/inprogress/macdonald_flow_polytope/:
ambient_theorem.md, §§3-4 and §§6-8; one_vertex_resolution.md, §9; and
stabilization.md, §6. The scripts check_flow_lattice_flags.py, check_flow_flags.py,
check_flow_flag_pairing.py, check_flow_plucker_resolution.py and
check_gr36_schreyer.py import helpers from this module.

Statements and ranges of inputs.

1. check_shapes(SIZE) runs over every skew pair (ν, λ) with ν nonempty,
   ν ≠ λ and |λ| ≤ SIZE. The character calculations also allow ν empty.
   For each pair it compares the centralizer obtained from the linear
   commutation equations with the description of H by chains, computes E
   and checks the two descriptions of F (ambient_theorem.md, §3). For each
   capacity s from the largest overlap of consecutive columns to
   k = |λ| - |ν| it checks the bounds on the weights of I, the trivial
   weights, and the sign and both exponents of the endpoint identity (8)
   (§4). These character identities do not need a supported first input.
2. check_example() treats the three corners T = ((2,1),(2,1);(3,2,1)) of
   §6. It straightens the 35 incomparable pairs of maximal minors of a
   generic three by six matrix, enumerates the 26,732 projected flows in
   328 margins, and checks (12) as an identity of Laurent polynomials in
   q, u and three endpoint characters w1, w2, w3, with 865 terms. It also
   evaluates the cleared numerator and the integral Macdonald pairing at
   q = 2, t = 3.
3. check_square() treats the square T = ((2,2),(2);(2,2,2)) of §7. It
   multiplies each of the four single-unit path weights by 1 + t/q
   before evaluating at q = 2, t = -2. The resulting values sum to zero,
   verifying cancellation of the simple poles in this fibre at that
   specialization. It enumerates the 194,878
   projected flows in 65 margins. Each of the 4,624 fibres fixes a direct
   mask and both total margins; for each of the 85 pairs of through
   margins it checks by exact division that the fibre sums are integral
   Laurent polynomials (one_vertex_resolution.md, §9). It applies the
   construction of stabilization.md, §3, to all fibres, and prints the
   ranks, the number of identity pairs and the lower bound on the number
   of generators of stabilization.md, §6. It evaluates the same masks and
   blocks for the separated columns of (3,3,1,1)/(2,2) at q = 2, t = 3,
   and it checks (13) as an identity of Laurent polynomials. The four
   input coefficients of μ = (2,2) are those of (13) in the note
   bdd_kernel_flows.md, §5, on the unpushed branch
   codex/bdd-circular-lattice (commit fd31fdf).

Exponents are pairs (power of q, power of u) with u = 1/t. The example of
three corners also keeps three independent endpoint characters.

Commands, from the repository root:

    python3 -B checks/check_flow_tangent_cone.py --size 12
    python3 -B checks/check_flow_tangent_cone.py --size 13

The default SIZE is 12. The notes record runs with both sizes. The script
uses only the Python 3 standard library. On 14 December 2026 the run with
--size 13 took 17 seconds. Every check is an assert statement, so do not
run the script with -O.

Expected output. The first line, "Column, orbit and Euler checks", reports
{'capacities': 43464, 'skew': 8583, 'square': 1526} for --size 12 and
{'capacities': 78890, 'skew': 14688, 'square': 2890} for --size 13. The
other lines do not depend on SIZE:

    Straightened incomparable pairs 35
    Projected flows 26732 margins 328
    At q=2, t=3 the numerator and pairing are 11118272/27 66709632
    Flow and Plücker Laurent polynomials agree in five variables, terms 865
    Square (1+z) times single-unit path weights at q=2, t=-2: [Fraction(-1260, 1), Fraction(-1260, 1), Fraction(2520, 1), Fraction(0, 1)]
    Square flows 194878 margins 65
    Mask and margin fibres 4624 distinct through margins 85
    Every square fibre is integral Laurent
    Square generator lower bound 6331634 including 41226 at saturation
    Square resolution ranks [172554, 1066990, 2678027, 3633948, 2958513, 1499836, 472866, 90864, 10408, 806, 87, 12, 1]
    Square identity pairs 6290408
    Square Laurent identity verified, numerator at q=2, t=3 8377600/3
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def sub(x, y):
    return add(x, neg(y))


def combine(*terms):
    """Signed sum of Laurent polynomials, retaining negative coefficients."""
    out = Counter()
    for sign, a in terms:
        for x, n in a.items():
            out[x] += sign*n
    return Counter({x: n for x, n in out.items() if n})


def dual(a):
    return Counter({neg(x): n for x, n in a.items()})


def shift(a, w):
    return Counter({add(x, w): n for x, n in a.items()})


def mul(a, b):
    return combine(*((n, shift(a, x)) for x, n in b.items()))


def tri(n):
    return n*(n+1)//2


def partitions(n, bound):
    if not n:
        yield ()
    for x in range(1, min(n, bound)+1):
        for rest in partitions(n-x, x):
            yield (x,)+rest


def subshapes(cols, bound):
    if not cols:
        yield ()
        return
    for x in range(min(cols[0], bound)+1):
        for rest in subshapes(cols[1:], x):
            yield (x,)+rest


def cells(cols):
    return {(i, j) for i, height in enumerate(cols) for j in range(height)}


def centralizer(skew, steps):
    """Solve the partial-shift commutation equations by identifying entries.

    The first index of an entry is its source. None denotes a forced zero.
    """
    parent = {None: None}

    def root(k):
        parent.setdefault(k, k)
        while k != parent[k]:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k

    for step in steps:
        for i, j in product(skew, repeat=2):
            a, b = add(i, step), sub(j, step)
            lhs = (a, j) if a in skew else None
            rhs = (i, b) if b in skew else None
            parent[root(lhs)] = root(rhs)
    degrees = {}
    for i, j in product(skew, repeat=2):
        k = root((i, j))
        if k != root(None):
            assert degrees.setdefault(k, sub(i, j)) == sub(i, j)
    return Counter(degrees.values())


def check_pair(V, L):
    """Compare the two virtual ambient changes before taking Euler factors."""
    q, u, beta, zero = (1, 0), (0, 1), (1, 1), (0, 0)
    nu, lam = cells(V), cells(L)
    skew = lam-nu
    k = len(skew)
    h = [l-v for l, v in zip(L, V)]
    active = [i for i, a in enumerate(h) if a]
    pairs = list(product(active, repeat=2))
    # Directly form B, the binomials of A, and the mixed normal hooks.
    B, A, mixed, T, H = (Counter() for _ in range(5))
    for i, j in lam:
        arm = sum(y == j and x > i for x, y in lam)
        B[(arm, j-L[i]) if h[i] else (arm+1, j-L[i]+1)] += 1
        mixed[arm+1, j-V[i]+1] += 1
    for i, j in nu:
        arm = sum(y == j and x > i for x, y in nu)
        B[(arm+1, j-V[i]+1) if h[i] else (arm, j-V[i])] += 1
        mixed[-arm, L[i]-j] += 1

    def label(i, j, p):
        return (1+i-j, V[i]-L[j]+1+p)

    d = 0
    for i, j in pairs:
        if i < j:
            d += h[j]
            for heights, sign in ((L, 1), (V, -1)):
                for l in range(heights[i]-heights[j]):
                    A[j-i+1, -l] += sign
                    A[j-i, -1-l] -= sign
        for p in range(h[j]):
            w = label(i, j, p)
            T[w] += 1
            if p < h[i]:
                H[sub(w, q)] += 1

    # Check H and compute E using the actual partial shift matrices.
    assert centralizer(skew, (u,)) == H
    E = centralizer(skew, (q, u))
    orbit = combine((1, H), (-1, E))
    normal = combine((1, mixed), (-1, shift(dual(E), beta)))
    extra = shift(dual(orbit), beta)
    assert all(n > 0 for x in (normal, orbit, extra) for n in x.values())
    assert not (normal[zero] or extra[zero])

    # Check the commuting-slice character independently by its two descriptions.
    end = Counter(sub(i, j) for i, j in product(skew, repeat=2))
    ext = combine((1, E), (1, shift(dual(E), beta)), (-1, end),
                  (1, shift(end, q)), (1, shift(end, u)), (-1, shift(end, beta)))
    quotient = combine((1, shift(H, q)), (-1, orbit))
    assert all(n > 0 for n in quotient.values())
    assert ext == quotient + shift(dual(quotient), beta)
    overlap = max([0]+[L[i+1]-V[i] for i in range(len(L)-1)])
    flow = combine((1, B), (-1, A), (1, T), (-1, shift(T, neg(beta))))
    # At every admissible capacity, compare the formal characters, signs
    # and monomial exponents, even when individual labels are trivial.
    for s in range(overlap, k+1):
        slots, padded, high, marked = (Counter() for _ in range(4))
        for i, j in pairs:
            for p in range(s):
                w = label(i, j, p)
                slots[w] += 1
                if p >= min(h[i], h[j]):
                    padded[w] += 1
                if ((i+1 < len(L) and p < L[i+1]-V[i]) or
                        (j > 0 and p < L[j]-V[j-1])):
                    marked[w] += 1
            for p in range(s, min(h[i], h[j])):
                high[label(i, j, p)] += 1
        assert not (high[zero] or padded[zero])
        assert orbit <= marked and orbit <= slots
        assert slots[zero] == orbit[zero]
        difference = combine((1, flow), (-1, slots), (-1, normal),
                             (-1, high), (1, padded), (1, extra))
        assert difference == combine((-1, dual(difference)))
        positive = [(w, v) for w, v in difference.items() if w > zero]
        dx, dy = [sum(w[i]*v for w, v in positive) for i in range(2)]
        assert (sum(v for _, v in positive) + k - len(lam)) % 2 == 0
        assert dx-d == sum(x for x, _ in nu)
        assert dy-d == tri(k)-sum(y+1 for _, y in lam)
    return k-overlap+1


def check_shapes(size):
    counts = Counter()
    for n in range(1, size+1):
        for lam in partitions(n, n):
            for nu in subshapes(lam, n):
                if nu == lam:
                    continue
                counts["capacities"] += check_pair(nu, lam)
                counts["skew"] += 1
                counts["square"] += int(any(lam[i+1]-nu[i] >= 2
                                            for i in range(len(lam)-1)))
    print("Column, orbit and Euler checks", dict(counts))

# Independent comparison for the three added corners. A degree is an
# exponent vector in q,u,w_1,w_2,w_3. The three w's need not be specialized.
ZERO = (0,)*5
ONE = Counter({ZERO: 1})
Q, U, *W = [tuple(int(i == j) for j in range(5)) for i in range(5)]
T = neg(U)
Z = sub(T, Q)


def euler(w):
    return combine((1, ONE), (-1, shift(ONE, w)))


def all_margins():
    """All feasible margins from the cube, without return-table multiplicity."""
    out = Counter()
    for mask in product(range(2), repeat=9):
        r = tuple(sum(mask[3*i:3*i+3]) for i in range(3))
        c = tuple(sum(mask[i::3]) for i in range(3))
        out[r, c] += 1
    return out


def direct_sum():
    """Enumerate the 0-1 masks and the remaining one-vertex flows.

    The word polynomial for (2,1) is
    (t-1)(q-1) ((qt^2-1)e_1 - (t^3-1)).
    """
    masks = all_margins()
    c1 = combine((-1, mul(mul(euler(T), euler(Q)), euler((1, -2, 0, 0, 0)))))
    c0 = mul(mul(euler(T), euler(Q)), euler((0, -3, 0, 0, 0)))
    scalar = shift(c1, neg(add(Z, Z)))
    inactive = combine((1, c0), (1, mul(scalar, Counter([ZERO, Z, add(Z, Z)]))))
    active = [mul(scalar, Counter({tuple(j*x for x in Z): (-1)**j*comb(k-1, j)
                                  for j in range(k)})) for k in range(1, 7)]
    total = Counter()
    count = 0
    for r, c in masks:
        degree = (sum(r), 0) + tuple(a-b for a, b in zip(r, c))
        for (x, y), multiplicity in masks.items():
            if any(i > j for i, j in zip(x+y, r+c)):
                continue
            count += multiplicity
            occupied = sum(i < j for i, j in zip(x+y, r+c))
            poly = active[occupied-1] if occupied else inactive
            sign = (-1)**sum(x)
            for w, v in poly.items():
                total[add(w, degree)] += sign*multiplicity*v
    assert len(masks) == 328 and count == 26732
    print("Projected flows", count, "margins", len(masks))
    return combine((1, total))


TRIPLES = tuple(combinations(range(6), 3))


def leq(x, y):
    return all(i <= j for i, j in zip(x, y))


def minors(x, y):
    """Product of two maximal minors of a generic 3 by 6 matrix."""
    def terms(cols):
        for p in permutations(cols):
            invs = sum(a > b for a, b in combinations(p, 2))
            yield p, (-1)**invs

    out = Counter()
    for (a, ca), (b, cb) in product(terms(x), terms(y)):
        out[tuple(tuple(sorted((i, j))) for i, j in zip(a, b))] += ca*cb
    return combine((1, out))


def check_straightening():
    """Straighten each incomparable pair using distinct diagonal terms.

    The lexicographically least pair of row entries in each consecutive
    row gives the product of diagonal terms. Each replacement strictly
    decreases the sorted list of column triples.
    """
    basis = {}
    for x in TRIPLES:
        for y in TRIPLES:
            if leq(x, y):
                p = minors(x, y)
                w = tuple(zip(x, y))
                assert min(p) == w and p[w] == 1 and w not in basis
                basis[w] = (x, y, p)
    count = 0
    for x, y in combinations(TRIPLES, 2):
        if leq(x, y):
            continue
        count += 1
        p = minors(x, y)
        while p:
            w = min(p)
            a, b, replacement = basis[w]
            assert a < x and leq(a, b)
            p = combine((1, p), (-p[w], replacement))
    print("Straightened incomparable pairs", count)


def grassmann():
    """Chain sum for the multigraded numerator of the Plücker cone."""
    pivot = (2, -1, 0, 0, 0)
    weights = {}
    for x in TRIPLES:
        w = pivot
        for i in range(3):
            if i not in x:
                w = sub(w, W[i])
            if i+3 in x:
                w = add(w, sub(add(Q, W[i]), pivot))
        weights[x] = w
    assert weights[3, 4, 5] == (-1, 2, 0, 0, 0)

    @cache
    def numerator(labels):
        if not labels:
            return ONE
        x, *rest = labels
        good = tuple(y for y in rest if leq(x, y))
        with_x = shift(numerator(good), weights[x])
        for y in rest:
            if y not in good:
                with_x = mul(with_x, euler(weights[y]))
        return combine((1, mul(euler(weights[x]), numerator(tuple(rest)))), (1, with_x))

    return numerator(TRIPLES)


def check_example():
    check_straightening()
    kernel = direct_sum()
    cone = mul(grassmann(), mul(euler(Q), euler(U)))
    assert kernel == shift(cone, (1, -6, 0, 0, 0))
    # The first, second and third added corner have weights u^2, qu, q^2.
    value = sum(c * Fraction(2)**(a+d+2*e) * Fraction(1, 3)**(b+2*i+d)
                for (a, b, i, d, e), c in kernel.items())
    # Restore the endpoint factor q*t^4 for the full pairing.
    assert value == Fraction(11118272, 27) and 2*3**4*value == 66709632
    print("At q=2, t=3 the numerator and pairing are", value, 2*3**4*value)
    print("Flow and Plücker Laurent polynomials agree in five variables, terms", len(kernel))



def mon(i=0, j=0):
    return (i, j, 0, 0, 0)


def times(*polys):
    result = ONE
    for p in polys:
        result = mul(result, p)
    return result


def square_masks():
    """Two binary levels per position, grouped by margins and level sum."""
    out = Counter()
    for bits in product(range(2), repeat=8):
        a, b, c, d = [sum(bits[i:i+2]) for i in range(0, 8, 2)]
        out[(a+b, c+d), (a+c, b+d), sum(bits[1::2])] += 1
    return out


def square_flows():
    """Split boundary amounts over the two intermediate vertices.

    After fixing the first vertex inflows and outflows the balance gives
    the amount sent along the two parallel internal edges.
    """
    masks = square_masks()
    margins = {(r, c) for r, c, _ in masks}
    out = Counter()
    count = fibres = 0
    through = {}
    for r, c in margins:
        for (x, y, level), mult in masks.items():
            R, C = sub(r, x), sub(c, y)
            if min(R+C) < 0:
                continue
            fibres += mult
            # Masks with the same through margins translate the same list
            # of internal paths by a signed monomial. Count the list once.
            new = (R, C) not in through
            paths = through.setdefault((R, C), Counter())
            for split in product(*(range(l+1) for l in R+C)):
                d, b = split[:2], split[2:]
                transfer = sum(b)-sum(d)
                if transfer < 0:
                    continue
                first, second = sum(b) > 0, sum(R)-sum(d) > 0
                used = sum(l > 0 for l in split+sub(R+C, split))
                for a in range(transfer+1):
                    count += mult
                    key = (first, second, used, a, transfer-a)
                    if new:
                        paths[key] += 1
                    out[key, sum(r), r[1]-c[1], level] += (-1)**sum(x)*mult
    assert len(margins) == 65 and count == 194878
    assert fibres == 4624 and len(through) == 85
    print("Square flows", count, "margins", len(margins))
    print("Mask and margin fibres", fibres, "distinct through margins", len(through))
    return out, through


def square_resolution(templates, normals):
    """Apply the stabilization proof on all 4,624 square fibres.

    Record module ranks and the exact Euler characters. Each inserted term
    is the lower copy of a two-term identity, with its upper copy assigned
    to the saturated fibre. The unlabelled resolution is the Koszul complex
    of the twelve linear equations. No large polynomial matrices are needed.
    """
    margins = {(r, c) for r, c, _ in square_masks()}
    top = ((4, 4), (4, 4))
    common = mon(2, -10)
    ranks, remainder = Counter(), Counter()
    for bits in product(range(2), repeat=len(normals)):
        w = tuple(sum(bit*v[j] for v, bit in zip(normals, bits)) for j in range(5))
        ranks[sum(bits)] += 1
        remainder[w] += (-1)**sum(bits)
    assert sum(ranks.values()) == 4096
    fibres = lower_bound = 0
    for r, c in margins:
        physical = mon(sum(r)+r[1]-c[1], -sum(r))
        for bits in product(range(2), repeat=8):
            a, b, d, e = [sum(bits[i:i+2]) for i in range(0, 8, 2)]
            R, C = sub(r, (a+b, d+e)), sub(c, (a+d, b+e))
            if min(R+C) < 0:
                continue
            fibres += 1
            # A generator contributes a single signed monomial. Neither
            # the physical node monomial nor the mask changes this norm.
            lower_bound += sum(map(abs, templates[R, C].values()))
            if (R, C) == top:
                assert sum(bits) == 0
                continue
            # The template uses degrees 0 and 1 according to the sign.
            # Translating it by the mask adds its cardinality and weight.
            slots = sum(bits)
            lev = sum(bits[1::2])
            mask = mon(slots+d-b, lev-slots)
            node = mon(sum(R)+R[1]-C[1], -sum(R))
            assert add(node, mask) == add(physical, mon(0, lev))
            for w, val in templates[R, C].items():
                degree = (val < 0) + slots
                lower = add(sub(add(w, node), common), mask)
                mult = abs(val)
                ranks[degree] += mult
                ranks[degree+1] += mult
                signed = mult*(-1)**degree
                assert signed == (-1)**slots*val
                remainder[lower] -= signed
    assert fibres == 4624
    # The entire residual character belongs to the remaining top fibre.
    expected = shift(templates[top], mon(8, -8))
    assert shift(combine((1, remainder)), common) == expected
    assert sum(map(abs, expected.values())) == 41226 > 4096
    assert lower_bound == 6331634
    assert sum(ranks.values()) == 4096 + 2*6290408
    print("Square generator lower bound", lower_bound, "including 41226 at saturation")
    print("Square resolution ranks", [ranks[i] for i in range(max(ranks)+1)])
    print("Square identity pairs", (sum(ranks.values())-4096)//2)


def check_square():
    """Compare both sides at the double overlap, after clearing block scalars."""
    eta = euler(Z)
    zp = Counter([ZERO, Z])
    two = Counter({ZERO: 2})
    den = times(two, eta, eta, zp)
    # The four input coefficients A, B, C and D_0 of mu = (2,2) for the words
    # e_1^2, e_2, e_1 and 1, from (13) in the note bdd_kernel_flows.md, section 5,
    # on the unpushed branch codex/bdd-circular-lattice (commit fd31fdf), each
    # multiplied by the common input scalar q-1. Signs use euler(w) = 1-w.
    qt, qt2 = euler(mon(1, -1)), euler(mon(1, -2))
    one, two_step = euler(T), euler(mon(0, -2))
    c11 = times(euler(Q), qt, qt, qt2)
    c2 = combine((-1, times(euler(Q), one, Counter([ZERO, Q]), qt, qt2)))
    c1 = combine((-1, times(euler(Q), euler(Q), Counter([ZERO, T]), qt2, two_step)))
    c0 = times(euler(Q), one, euler(mon(0, -4)), Counter({Q: -1, T: 1}))

    @cache
    def block(first, second):
        # All block weights are multiplied by den = 2(1-z)^2(1+z).
        h = int(first)+int(second)
        pair = times(two, zp, *([eta, zp]*(2-h)))
        p11 = shift(mul(c11, pair), neg(add(Z, Z)))
        if h == 2:
            d = two
        elif h == 1:
            d = mul(eta, Counter({ZERO: 2, Z: 1}))
        else:
            d = den
        p2 = shift(mul(c2, d), neg(Z))
        if not second:
            p1 = shift(times(c1, two, zp, eta, *([] if first else [eta, zp])), neg(Z))
        else:
            p1 = Counter()
        p0 = Counter() if h else mul(c0, den)
        return combine((1, p11), (1, p2), (1, p1), (1, p0)), p11

    @cache
    def factor(first, second, used, a, b):
        both, separate = block(first, second)
        # A positive B edge is allowed only in the two singleton blocks.
        poly = times(separate if b else both, *([eta]*(used+(a > 0)+(b > 0))))
        if a:
            poly = combine((-1, shift(poly, tuple((a-1)*k for k in Z))))
        return shift(poly, mon(0, b))

    # Empty direct mask, one unit between a source and the sink of the
    # same column. There are four paths. At q=2, t=-2 we have z=-1.
    # Evaluate (1+z) times the physical summand by removing this factor
    # from the common denominator before substituting. M_ii=q*t.
    def pole(first, second, a, b):
        poly = factor(first, second, 2, a, b)
        numerator = sum(c * Fraction(2)**i * Fraction(-1, 2)**j
                        for (i, j, *_), c in poly.items())
        return -4*numerator/8  # 2*(1-z)^2 = 8

    paths = [pole(True, False, 0, 0), pole(False, True, 0, 0),
             pole(True, True, 1, 0), pole(True, True, 0, 1)]
    print("Square (1+z) times single-unit path weights at q=2, t=-2:", paths)
    assert paths == [-1260, -1260, 2520, 0] and sum(paths) == 0

    total, separated = Counter(), Counter()
    all_flows, through = square_flows()
    for (key, size, diff, level), coeff in all_flows.items():
        if coeff:
            square_w = mon(size+diff, level-size)
            separate_w = mon(size+2*diff, level-size-2*diff)
            for degree, val in factor(*key).items():
                total[add(square_w, degree)] += val*coeff
                separated[add(separate_w, degree)] += val*coeff

    # Check integrality for each fibre before specializing the node weights.
    # Divide by 2*(1-z)^2*(1+z) in descending q degree. Its leading
    # coefficient is 2. A nonzero quotient has minimum q degree exactly
    # three above the minimum degree of the numerator.
    templates = {}
    for margins, paths in through.items():
        num = combine(*((count, factor(*key)) for key, count in paths.items()))
        rem, quotient = num.copy(), Counter()
        lower = min((w[0] for w in num), default=0) + 3
        while rem:
            w = max(rem)
            assert w[0] >= lower and rem[w] % 2 == 0, (margins, w, rem[w])
            quotient[w] = rem[w]//2
            rem = combine((1, rem), (-quotient[w], shift(den, w)))
        assert mul(quotient, den) == num
        templates[margins] = quotient
    print("Every square fibre is integral Laurent")

    def evaluate(poly):
        return sum(c * Fraction(2)**a * Fraction(1, 3)**b
                   for (a, b, *_), c in poly.items())

    # The same masks and blocks with the separated columns of (3,3,1,1)/(2,2)
    # test words which vanish at the double wall.
    assert evaluate(separated)*57024 == 25436542095360*evaluate(den)
    # Cyclic W gives a diagonal germ in T_mu + T_mu. The additional
    # zero directions have weights beta, beta*u, u, u^2.
    tangent = [w for a, l in product(range(2), repeat=2)
               for w in (mon(a+1, -l), mon(-a, l+1))]
    orbit_dual = [mon(1, 1), mon(1, 2), U, mon(0, 2)]
    cone = times(*(euler(w) for w in tangent+orbit_dual))
    square_resolution(templates, tangent+orbit_dual)
    numerator = shift(cone, mon(2, -10))
    assert combine((1, total)) == mul(numerator, den)
    value = evaluate(numerator)
    assert value == Fraction(8377600, 3) and value*Fraction(18603, 56) == 927669600
    print("Square Laurent identity verified, numerator at q=2, t=3", value)
    return templates


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=12)
    check_shapes(parser.parse_args().size)
    check_example()
    check_square()
