#!/usr/bin/env python3
"""Exact checks for notes/inprogress/flow-geometry/hook-resolution.md.

    sage -python -B tools/check_flow_hook_resolution.py --columns 5 --size 13

Compute the free terms from the projected flows by grouping equal row
and column orbits. Independently compute Hilbert numerators over QQ from
the scheme ideals. No matrices of a large free resolution are stored.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb

from sage.all import QQ, PolynomialRing, identity_matrix, matrix


def masks(n):
    """Number of binary matrices at each sorted pair of margins."""
    counts = Counter({((), (0,)*n): 1})
    for _ in range(n):
        new = Counter()
        for (r, c), mult in counts.items():
            for bits in product(range(2), repeat=n):
                rr = tuple(sorted((*r, sum(bits))))
                cc = tuple(sorted(a+b for a, b in zip(c, bits)))
                new[rr, cc] += mult
        counts = new
    assert sum(counts.values()) == 2**(n*n)
    return counts


@cache
def completions(low, high):
    """Distinct permutations of high above low, by number of strict slots."""
    if not low:
        return ((0, 1),)
    if any(a > b for a, b in zip(low, high)):
        return ()
    out = Counter()
    for i, a in enumerate(high):
        if a < low[-1] or (i and a == high[i-1]):
            continue
        for h, ways in completions(low[:-1], high[:i]+high[i+1:]):
            out[h + (a > low[-1])] += ways
    return tuple(out.items())


def flow_counts(n):
    """Count each forward point once. The witness is never a decoration."""
    ways = masks(n)
    out = Counter()
    for (x, y), mult in ways.items():
        for r, c in ways:
            if sum(r) < sum(x):
                continue
            a = completions(x, r)
            if not a:
                continue
            b = completions(y, c)
            for i, ci in a:
                for j, cj in b:
                    out[sum(x), sum(r), i+j] += mult*ci*cj
    assert sum(v for (_, _, h), v in out.items() if not h) == 2**(n*n)
    return out


def free_terms(n, counts):
    """F by (homological degree, beta exponent before D, total margin)."""
    terms = Counter()
    m = 2*n-1
    for (d, margin, h), mult in counts.items():
        for p in range(h if h else n):
            i = d+m-(p if h else 2*p)
            terms[i, m-p, margin] += mult*(comb(h-1, p) if h else 1)
    return terms


def numerator(ideal, weights, ring):
    """Compare the full Hilbert numerator with the indicated coordinate grading."""
    return ring(ideal.hilbert_numerator(grading=tuple(weights)).list())


def schemes(n):
    ring = PolynomialRing(QQ, "x", 2*n*n+2, order="degrevlex")
    x = ring.gens()
    a, b = x[0], x[-1]
    A = matrix(ring, n, n, x[1:n*n+1])
    B = matrix(ring, n, n, x[n*n+1:-1])
    minors = [A[i, j]*A[l, h]-A[i, h]*A[l, j]
              for i, l in combinations(range(n), 2)
              for j, h in combinations(range(n), 2)]
    ab = a*b*identity_matrix(ring, n)
    det = B.det()
    L = ring.ideal(minors+(A*B).list()+(B*A).list()+[det])
    if n >= 4:
        cone = ring.ideal(minors+(b*A).list()+(A*B+ab).list()+(B*A+ab).list())
        # Test both module inclusions and that the nilpotent was retained.
        assert a*b not in cone and a*b*b in cone
        assert all(b*f in cone for f in A.list())
        middle = cone+ring.ideal(b)
        assert all(det*f in middle for f in A.list())
    elif n == 3:
        cone = ring.ideal((b*A-B.adjugate()).list()+(a*B+A.adjugate()).list()
                          +(A*B+ab).list()+(B*A+ab).list())
    else:
        cone = ring.ideal([a]+B.list())
    if n >= 4:
        # The determinant extension has no further relations in the middle quotient.
        assert det not in middle and b not in cone
        middle_h = numerator(middle, [1]*len(x), PolynomialRing(QQ, "t"))
        t = middle_h.parent().gen()
        assert middle_h+(t-t**3)*(1-t)**(n*n) == numerator(cone, [1]*len(x), t.parent())
        assert middle_h == ((1-t)*numerator(L, [1]*len(x), t.parent())
                            + t**n*(1-t)**(n*n+1))
    return L, cone


def check_column_count(n):
    counts = flow_counts(n)
    terms = free_terms(n, counts)
    f = sum(terms.values())
    # Include the two Koszul complexes for n >= 4.
    g = 2*f+(4 if n >= 4 else 2)*2**(n*n)
    if n == 2:
        g += 2*2**4  # one replacement and its partner per B subset
    print(f"n={n}: flows {sum(counts.values()):,}, F {f:,}, matrix terms {g:,}", flush=True)
    if n == 3:
        assert (sum(counts.values()), f, g) == (26732, 293736, 588496)

    L, cone = schemes(n)
    R = PolynomialRing(QQ, "t")
    t = R.gen()
    # Give A, B, b the indicated degrees. The degree of a follows from ab.
    for x, y, v in ([(1, 1, 1), (2, 1, 2), (1, 2, 1)] if n >= 4 else [(1, 1, 1)]):
        a = x+y-v
        weights = (a,)+(x,)*(n*n)+(y,)*(n*n)+(v,)
        KL = sum((-1)**i*mult*t**((x+y)*e-n*x+x*margin)
                 for (i, e, margin), mult in terms.items())
        assert KL == numerator(L, weights, R)
        delta = (1-t**x)**(n*n)
        if n >= 4:
            KG = ((1-t**v)*KL + t**v*(1-t**(a+v))*delta
                  + t**(n*y)*(1-t**v)*delta)
        else:
            ratio = (n-1)*y-x
            KG = (1-t**ratio)*KL+t**ratio*(1-t**(n*y))*delta
            if n == 2:
                assert KG == (1-t**2)*(1-t)**4
                # Move the 16 determinant generators from |P|+2 to |P|+1.
                KG += (t**2-t)*(1-t)**4
        assert KG == numerator(cone, weights, R)
        if (x, y, v) == (1, 1, 1):
            H, rem = KG.quo_rem((1-t)**(n*n+1))
            assert not rem
            print("  cone h-vector", H.list(), "multiplicity", H(1), flush=True)
        print("  exact conormal and cone numerators agree for", (x, y, v), flush=True)


def check_point_weights(limit):
    """Compare the decorations at one flow with the edge rule symbolically.

    Remove the common signed mask and margin monomial. All remaining
    dependence is on size, number of columns and occupied endpoints.
    """
    from sage.all import LaurentPolynomialRing
    from math import prod
    q, u = LaurentPolynomialRing(QQ, names=("q", "u")).gens()
    beta, t = q*u, u**-1
    tests = 0
    for k in range(2, limit+1):
        e = (1-q)*prod(1-u**i for i in range(1, k-1))
        factor = q*t**(k*(k+1)//2)*e
        constant = (q-1)*prod(t**i-1 for i in range(1, k-1))
        for n in range(2, k+1):
            D = beta**n*t**k
            b = beta**(n-1)*D**-1
            for h in (0, *range(2, 2*n+1)):
                m = 2*n-1
                if h:
                    L = sum((-1)**(m-p)*comb(h-1, p)*beta**(m-p)
                            for p in range(h))*D**-1
                    S = (1-beta**-1)**(h-1)
                else:
                    L = sum((-1)**(m-2*p)*beta**(m-p) for p in range(n))*D**-1
                    S = sum(beta**(-p) for p in range(n))
                shift = (1-b)*L
                if not h:
                    shift += b*(1-beta)+beta*b*(1-b)
                assert shift == (1-b)*L + int(h == 0)*b*(1-beta*b)
                edge = (q*t**(k-1)-1)*beta**(n-1)*S - int(h == 0)*(t**k-1)
                assert factor*shift == constant*edge
                tests += 1
    print("Exact two-variable point-weight comparisons", tests, flush=True)


def check_germ(V, L, k, active, edge):
    """Compare the two reductions of the ambient character before taking Euler sums."""
    from check_flow_tangent_cone import (
        cells, centralizer, add, sub, shift, combine, dual,
    )
    from check_flow_jets import (
        Q, U, ZERO, BETA, tangent, minus, partner, check_weights, input_shape,
    )
    skew = cells(L)-cells(V)
    n = len(active)
    M = Counter((1+i-j, V[i]-L[j]+1) for i, j in product(active, repeat=2))
    assert M[ZERO] == len(edge)
    a, b = (2, 2-k), (-1, k-1)
    D = (n, n-k)
    assert add(a, b) == BETA and sub((n-1, n-1), D) == b
    assert sum(1+V[i]-L[i] for i in active) == D[1]
    end = Counter(sub(i, j) for i, j in product(skew, repeat=2))
    H = centralizer(skew, (U,))
    E = centralizer(skew, (Q, U))
    I = minus(H, E)
    assert I <= M
    # The omitted entries in the y matrix have source at the top, target at the bottom.
    block = Counter(add(U, sub(i, j)) for i, j in product(skew, repeat=2)
                    if add(i, U) in skew or sub(j, U) in skew)
    assert block+partner(M) == shift(end, U)
    L0 = tangent(V)
    for source in skew:
        L0[sub(ZERO, source)] += 1
        for target in cells(V):
            w = sub(target, source)
            L0[w] -= 1
            L0[add(w, Q)] += 1
            L0[add(w, U)] += 1
            L0[add(w, BETA)] -= 1
    L0 = combine((1, L0), (-1, E))
    assert all(x > 0 for x in L0.values())
    shifts = Counter([(1, -i) for i in range(k-2)]+[U])
    linear = Counter([Q]+[(0, i) for i in range(1, k-1)])
    pivots = Counter([a, b])
    mu = (k-1, 1)  # column lengths
    assert tangent(mu) == shifts+linear+pivots
    V1 = L0+tangent(mu)+minus(M, I)+shift(dual(H), U)
    assert sum(V1.values()) == 2*sum(L)+k+n*n
    assert not V1[ZERO]
    model = M+partner(M)+pivots
    orbit = minus(end, E)
    assert V1+orbit == L0+shifts+block+model+linear
    if edge:
        j = edge[0]
        star = Counter((1+l-r, 1+V[l]-L[r]) for l, r in product(active, repeat=2)
                       if l == j-1 or r == j)
        normal = minus(M, star)+partner(star)+Counter([b])
        o, shape = input_shape(V, L)
        assert shape == mu
        assert normal+linear == check_weights(V, L, mu, o)[1]
        if not any(V):
            assert I == Counter([ZERO, (1, 2-k)])
            high = minus(shift(H, Q), M)
            assert shifts == high+Counter([U])
            assert normal+linear == minus(tangent(mu), high)+partner(I)
        # The conormal tangent has exactly the star in A and the complementary B entries.
        assert minus(model, normal) == star+partner(minus(M, star))+Counter([a])
    else:
        assert not I
        free = minus(L0+shifts+block, orbit)
        assert sum(free.values()) == 2*sum(L)-n*n-1
        assert V1 == free+model+linear
        if n > 2:
            return
        normal = partner(M)+Counter([a])
    smooth = minus(V1, normal+linear)
    assert sum(smooth.values()) == 2*sum(L)


def shapes(size):
    """Independent support test via dual Jacobi-Trudi and vertical Pieri."""
    from check_flow_tangent_cone import partitions, subshapes
    from check_flow_jets import lr
    stats = Counter()
    for m in range(2, size+1):
        for L in partitions(m, m):
            for V in subshapes(L, m-2):
                k = m-sum(V)
                if k < 2:
                    continue
                stats["tested" if any(V) else "empty tested"] += 1
                active = tuple(i for i in range(len(L)) if V[i] < L[i])
                edge = [i for i in range(1, len(L)) for _ in range(max(L[i]-V[i-1], 0))]
                n = len(active)
                coeff = lr(V, L, (k-1, 1))
                assert coeff == (n-1 if not edge else int(len(edge) == 1))
                if not coeff:
                    continue
                check_germ(V, L, k, active, edge)
                if not any(V):
                    assert L == (k-1, 1)
                    stats["empty supported"] += 1
                    continue
                stats["supported"] += 1
                stats["one adjacency" if edge else f"vertical n={n}"] += 1
    print("Hooks through output size", size, dict(stats), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--columns", type=int, default=5)
    parser.add_argument("--size", type=int, default=13)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    check_point_weights(args.size)
    shapes(args.size)
    for n in range(2, args.columns+1):
        check_column_count(n)
