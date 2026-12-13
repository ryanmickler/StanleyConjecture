"""Check shifted multiplicity one using two independent formulas.

Run python3 -B checks/shifted_schur.py --max-output 10 from the repo root.
Use one-based entries and columns in tableaux and zero-based corner indices
for the partition helpers. Requires Python 3.9 or later.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import perm, prod

cache = lru_cache(None)


def partitions(n, bound):
    if n == 0:
        yield ()
    for k in range(min(n, bound), 0, -1):
        for tail in partitions(n - k, k):
            yield (k,) + tail


def contained(p, q):
    return len(p) <= len(q) and all(a <= b for a, b in zip(p, q))


@cache
def corners(p):
    return frozenset((i, a - 1) for i, a in enumerate(p)
                     if i + 1 == len(p) or a > p[i + 1])


def remove(p, b):
    i, j = b
    assert b in corners(p)
    return p[:i] + ((j,) if j else ()) + p[i + 1:]


def cells(p):
    for i, a in enumerate(p):
        for j in range(a):
            yield i, j, a - j - 1, sum(x > j for x in p[i+1:])


@cache
def hooks(p):
    return prod(a + l + 1 for _, _, a, l in cells(p))


def transpose(p):
    return tuple(sum(a > j for a in p) for j in range(p[0] if p else 0))


def det(rows):
    """Laplace expansion, omitting zero entries of the falling factorial matrix."""
    if not rows:
        return 1
    return sum((-1)**j * v * det(tuple(r[:j] + r[j+1:] for r in rows[1:]))
               for j, v in enumerate(rows[0]) if v)


@cache
def evaluation(mu, lam):
    """Evaluate the quotient of shifted Schur alternants of mu at lam."""
    if not contained(mu, lam):
        return 0
    n = len(lam)
    x = [a+n-i for i, a in enumerate(lam, 1)]
    powers = [a+n-i for i, a in enumerate(mu + (0,)*(n-len(mu)), 1)]
    vdm = prod(a-b for a, b in combinations(x, 2))
    val, rem = divmod(det(tuple(tuple(perm(a, k) for k in powers) for a in x)), vdm)
    assert not rem and (mu != lam or val == hooks(lam))
    return val


@cache
def inside(lam):
    return tuple(p for n in range(sum(lam)+1) for p in partitions(n, n)
                 if contained(p, lam))


@cache
def coefficient(mu, nu, lam):
    """Invert the triangular matrix of evaluations on the subdiagrams of lam."""
    if not (contained(mu, lam) and contained(nu, lam)):
        return 0
    value = evaluation(mu, lam) * evaluation(nu, lam)
    for rho in inside(lam):
        if rho != lam and contained(mu, rho) and contained(nu, rho):
            value -= coefficient(mu, nu, rho) * evaluation(rho, lam)
    c, rem = divmod(value, evaluation(lam, lam))
    assert not rem and c >= 0
    return c


@cache
def columns(height, bound):
    """List a decreasing column together with every subset of barred entries."""
    result = []
    for col in combinations(range(bound, 0, -1), height):
        for count in range(height+1):
            for barred in combinations(col, count):
                unbarred = tuple((a, t) for a, t in enumerate(col, 1) if t not in barred)
                result.append((col, barred[::-1], unbarred))
    return result


def tableaux(mu, nu, lam):
    """Yield the factors of each bounded barred tableau in Molev (2.2).

    Use the actual bottom-to-top chain test at each bar. Each factor
    records row, column, entry, and the two indices in z_left - z_right.
    """
    heights = transpose(mu) if mu else ()
    bounds = transpose(lam) if lam else ()

    def visit(j, prev, rho, factors):
        if j > len(heights):
            if tuple(rho) == lam:
                yield factors
            return
        for col, bars, unbars in columns(heights[j-1], bounds[j-1]):
            if any(a > b for a, b in zip(col, prev)):
                continue
            new = list(rho)
            for t in bars:
                if new[t-1] == lam[t-1] or (t > 1 and new[t-2] == new[t-1]):
                    break
                new[t-1] += 1
            else:
                # Each future column can add at most one box per row.
                if any(l-r > len(heights)-j for l, r in zip(lam, new)):
                    continue
                more = tuple((a, j, t, t-rho[t-1], t-j+a) for a, t in unbars)
                yield from visit(j+1, col, new, factors + more)

    yield from visit(1, (), nu + (0,)*(len(lam)-len(nu)), ())


def incidence_rank(triple, b):
    """Check simultaneous independence in §4 directly on Hom(I, R/I).

    Represent monomials by (x exponent, y exponent). A generator image
    coefficient is a scalar variable. Each syzygy identifies two variables
    or kills one, so a union-find computation gives exact ranks.
    """
    parent = {None: None}  # None represents the zero coefficient.

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def impose(x, y):
        u, v = root(x), root(y)
        parent[u] = v
        return int(u != v)

    def variables(factor, shape):
        cells = [(x, y) for y, w in enumerate(shape) for x in range(w)]
        gens = [(w, y) for y, w in enumerate(shape + (0,))
                if not y or shape[y-1] > w]
        for g in gens:
            for p in cells:
                var = factor, g, p
                parent[var] = var

        def image(g, m, p):
            # Coefficient of p in (m/g) times the image of generator g.
            x, y = (v-w+u for u, w, v in zip(g, m, p))
            return None if min(x, y) < 0 else (factor, g, (x, y))

        # Relations at all pairwise least common multiples.
        for g, h in combinations(gens, 2):
            lcm = max(g[0], h[0]), max(g[1], h[1])
            for p in cells:
                impose(image(g, lcm, p), image(h, lcm, p))

        def coeff(m, p):
            assert p in cells
            g = next(g for g in gens if g[0] <= m[0] and g[1] <= m[1])
            return image(g, m, p)

        return coeff

    coords = [variables(f, shape) for f, shape in enumerate(triple)]
    dim = len({root(x) for x in parent}) - 1
    assert dim == 2*sum(map(sum, triple))

    def equation(f, m, p):
        return impose(coords[f](m, p), coords[2](m, p))

    # Re-use the same space for the transposed equations.
    rank = 0
    for swap in (False, True):
        h, w = b[::-1] if swap else b
        shapes = [transpose(p) if swap and p else p for p in triple]

        def xy(x, y):
            return (y, x) if swap else (x, y)

        for f in (0, 1):
            for x in range(w):
                top = sum(a > x for a in shapes[f]) - 1
                rank += equation(f, xy(w, h), xy(x, top))
        for y in range(h):
            rank += equation(0, xy(shapes[2][y], y), xy(w, h-1))
    assert rank == 3*sum(b), (triple, b, rank)
    return rank


def check(limit):
    counts = Counter()
    for n in range(limit+1):
        for lam in partitions(n, n):
            for mu in inside(lam):
                for nu in inside(lam):
                    d = sum(mu) + sum(nu) - n
                    if d < 0:
                        continue
                    triple = mu, nu, lam
                    counts["ordered triples"] += 1
                    c = coefficient(*triple)
                    total = 0
                    for factors in tableaux(*triple):
                        counts["tableaux"] += 1
                        assert len(factors) == d
                        assert all(l < r for _, _, _, l, r in factors), (triple, factors)
                        total += prod(r-l for _, _, _, l, r in factors)
                        if c == 1 and d:
                            ((a, j, t, l, r),) = factors
                            assert a == 1 and (l, r) == (t-j, t-j+1)
                            assert (t-1, j-1) in set.intersection(*(set(corners(p)) for p in triple))
                    assert total == c, (triple, total, c)
                    if d == 0:
                        continue
                    shared = corners(mu) & corners(nu) & corners(lam)
                    if c == 1:
                        assert d == len(shared) == 1
                        counts["strict multiplicity one"] += 1
                        i, j = next(iter(shared))
                        counts["interior corners"] += int(i > 0 and j > 0)
                    if d == 1:
                        for b in shared:
                            reduced = tuple(remove(p, b) for p in triple)
                            assert coefficient(*reduced) == c
                            counts["deletions"] += 1
                            counts["independent equations"] += incidence_rank(reduced, b)
    print("Output size at most", limit, dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-output", type=int, default=10)
    args = parser.parse_args()
    check(args.max_output)
