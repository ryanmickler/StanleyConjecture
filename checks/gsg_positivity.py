"""Check sign slices and the bidegree of the alternating cone in seven indices.

Run sage -python -B checks/gsg_positivity.py from the project root.
Add --catalogue for the 159 quadratic models. Pass --from-jsonl gsgpart*.jsonl
to replay the detailed records described in notes/progress/geometric_group_search.md.
See notes/geometric_symmetries/orbit_rank.md for the proof and scope of each check.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path

from sage.all import Partitions, PolynomialRing, QQ, diagonal_matrix, matrix, vector

from gsg_alternating_cone import PAIRS, alternating, pfaffian


# Twice s_i and the k's of the vertex weights (k,-k) from §6 of the cone note.
CASES = [
    ("422", (-5, -3, -1, 1, 1, 3, 5), (-3, -1, -1, -1, 1, 1, 2)),
    ("332", (-4, -2, 0, 0, 2, 4, 6), (-2, -1, -1, 1, 1, 2, 2)),
    ("3311", (-3, -1, 1, 1, 3, 5, 5), (-1, -1, 1, 1, 1, 2, 3)),
]


def slice_dimension(mask, forms, ring):
    """Use one variable per pair, retaining A for True and B for False."""
    x = {i if bit else i + 21: u for i, (bit, u) in enumerate(zip(mask, ring.gens()))}
    restricted = [
        sum(c * prod(x[i] for i in m) for m, c in f.items() if all(i in x for i in m))
        for f in forms
    ]
    return int(ring.ideal(restricted).dimension())


def sign_slices():
    """Compare the sign rule with the full ideal on all 64 chambers modulo S7."""
    forms = list(alternating().values()) + [pfaffian(j) for j in combinations(range(7), 6)]
    ring = PolynomialRing(QQ, "z", 21)
    dims = {}
    for word in product("01", repeat=6):
        mask = [word[j - 1] == "1" for i, j in PAIRS]
        dims["".join(word)] = slice_dimension(mask, forms, ring)

    counts = Counter()
    balanced = {}
    for word, dp in dims.items():
        dm = dims[word.translate(str.maketrans("01", "10"))]
        counts[dp + dm] += 1
        assert (dp + dm == 21) == all(word[i] != word[i + 1] for i in range(4))
        if dp + dm == 21:
            balanced[word] = dp, dm
    assert counts == {21: 4, 23: 24, 25: 24, 27: 8, 29: 4}
    print("Dimension sums on K", dict(sorted(counts.items())))
    print("Equality", balanced)

    for nu, doubled, vertex in CASES:
        scores = sorted((2 * s - 1 for s in doubled), key=abs)
        word = "".join("1" if x > 0 else "0" for x in scores[1:])
        assert all((scores[i] + scores[j] > 0) == (word[j - 1] == "1") for i, j in PAIRS)
        dp, dm = balanced[word]
        vp = 1 + sum(k > 0 for k in vertex)
        vm = 1 + sum(k < 0 for k in vertex)
        assert (dp + vp, dm + vm) == (15, 15)
        print(nu, word, (dp, dm), "+", (vp, vm), "= (15, 15)")


def bidegree():
    """Integrate the quotient Euler class by summing over coordinate two-planes."""
    result = defaultdict(Fraction)
    for pair in PAIRS:
        # Give index i auxiliary weight i*t. The tangent Euler class is denom*t^10.
        denom = prod(k - i for i in pair for k in range(7) if k not in pair)
        # Each term is indexed by its powers of t and a. Homogeneity determines b.
        terms = {(0, 0): 1}
        factors = [(1, i + j) for i, j in PAIRS if (i, j) != pair]
        factors += [(0, -i - j) for i, j in PAIRS if i in pair or j in pair]
        for power, slope in factors:
            new = defaultdict(int)
            for (deg, exp), value in terms.items():
                new[deg, exp + power] += value
                if deg < 10:
                    new[deg + 1, exp] += value * slope
            terms = new
        for (deg, exp), value in terms.items():
            if deg == 10:
                result[exp] += Fraction(value, denom)
    assert all(v.denominator == 1 for v in result.values())
    coeff = {i: int(v) for i, v in sorted(result.items()) if v}
    assert coeff == dict(enumerate([42, 168, 336, 434, 395, 266, 140, 56, 14], 10))
    assert sum(coeff.values()) == 1851
    assert sum((-1) ** (21 - i) * v for i, v in coeff.items()) == -3
    print("Bidegree by exponent of a", coeff)


def restricted_class(doubled, alpha):
    """Evaluate the plane class on K using the fixed-point sum with repeated scores."""
    # Perturb index i by i*t. Compute the constant term at each coordinate plane,
    # including those with poles, which cancel only after summation.
    v = [QQ(s) * (alpha + 1) / 2 for s in doubled]
    value = QQ.zero()
    for pair in PAIRS:
        tangent = [(v[k] - v[i], k - i) for i in pair for k in range(7) if k not in pair]
        poles = sum(c == 0 for c, _ in tangent)
        coeff = [QQ.one()] + [QQ.zero()] * poles
        factors = [(v[i] + v[j] - 1, i + j) for i, j in PAIRS if (i, j) != pair]
        factors += [(alpha - v[i] - v[j], -i - j) for i, j in PAIRS if i in pair or j in pair]
        for c, slope in factors:
            coeff = [c * u + (slope * coeff[k - 1] if k else 0) for k, u in enumerate(coeff)]
        for c, slope in tangent:
            if c:
                for k in range(1, poles + 1):
                    coeff[k] -= coeff[k - 1] * slope / c
        value += coeff[poles] / prod(c if c else slope for c, slope in tangent)
    return value


@lru_cache(None)
def power_basis(n):
    """Compute the rows of the monomial basis in power sums by inverting p to m."""
    parts = list(Partitions(n))
    rows = []
    for rho in parts:
        terms = {(): 1}
        for k in rho:
            result = defaultdict(int)
            for mu, c in terms.items():
                # Multiplication by p_k increases one exponent i by k.
                for i in set(mu) | {0}:
                    nu = list(mu)
                    if i:
                        nu.remove(i)
                    nu.append(i + k)
                    result[tuple(sorted(nu, reverse=True))] += c * nu.count(i + k)
            terms = result
        rows.append([terms.get(tuple(mu), 0) for mu in parts])
    return parts, matrix(QQ, rows).inverse()


def integral_jack(shape, alpha):
    """Solve triangularity and orthogonality over QQ, with leading lower-hook product."""
    parts, basis = power_basis(sum(shape))
    b = basis[parts.index(list(shape)) :, :]
    weights = [rho.centralizer_size() * alpha ** len(rho) for rho in parts]
    gram = b * diagonal_matrix(QQ, weights) * b.transpose()
    lower = prod(
        alpha * (k - j - 1) + 1 + sum(l > j for l in shape[i + 1 :])
        for i, k in enumerate(shape) for j in range(k)
    )
    tail = gram[1:, 1:].solve_right(-lower * gram[1:, 0].column(0))
    row = vector(QQ, [lower] + list(tail)) * b
    return {tuple(rho): c for rho, c in zip(parts, row) if c}


def jack_check():
    """Compare the signed cone and the norm-cleared pairing at 31 integer parameters."""
    points = {nu: [] for nu, _, _ in CASES}
    for a in range(1, 32):
        mu = integral_jack((3, 2, 2), a)
        lam = integral_jack((5, 4, 3, 2, 1), a)
        dual = {
            tuple(rho): lam.get(tuple(rho), 0) * rho.centralizer_size() * a ** len(rho)
            for rho in Partitions(15)
        }
        for nu, doubled, vertex in CASES:
            second = integral_jack(tuple(map(int, nu)), a)
            pairing = sum(
                x * y * dual[tuple(sorted(p + q, reverse=True))]
                for p, x in mu.items() for q, y in second.items()
            )
            # The sign (-1)^15 and the two vertex partners of weights -1 and a.
            external = a * prod(a - 1 - k * (a + 1) for k in vertex)
            assert pairing == external * restricted_class(doubled, a)
            points[nu].append((a, pairing))
    ring = PolynomialRing(QQ, "alpha")
    for nu, values in points.items():
        pairing = ring.lagrange_polynomial(values)
        assert all(c >= 0 and c.denominator() == 1 for c in pairing)
        print(nu, "Jack pairing", pairing.factor())


def quadratic_slice(record, positive):
    """Compute the dimension or exhibit a sufficient coordinate subspace."""
    keep = [i for i, (a, b) in enumerate(record["plane_weights"]) if (a > b) == positive]
    if record["coordinates"] == 54:
        # Avoid an expensive Groebner basis at (221,4321;54321). Test the
        # subspaces in the stored basis and fall back if that basis changes.
        support = (
            {18, 19, 20, 29, 30, 32, 45, 46, 48, 49, 50, 51, 53}
            if positive else
            {0, 1, 3, 6, 7, 8, 13, 14, 15, 16, 17, 37, 38, 39, 40, 41, 52}
        )
        if support.issubset(keep) and all(
            i not in support or j not in support
            for f in record["forms"] for c, i, j in f["terms"]
        ):
            return len(support), True
    ring = PolynomialRing(QQ, "q", len(keep))
    x = dict(zip(keep, ring.gens()))
    restricted = [
        sum(QQ(c) * x[i] * x[j] for c, i, j in f["terms"] if i in x and j in x)
        for f in record["forms"]
    ]
    return int(ring.ideal(restricted).dimension()), False


def catalogue(files):
    """Test the quadratic bounds only. Higher equations can change the result."""
    from gsg_catalogue import records

    counts = Counter()
    for r in records(files):
        n = r["coordinates"]
        assert all((a > 0 >= b) or (a <= 0 < b) for a, b in r["plane_weights"])
        dp, bp = quadratic_slice(r, True)
        dm, bm = quadratic_slice(r, False)
        if bp or bm:
            assert dp + dm > n // 2
        assert n % 2 == 0 and dp + dm >= n // 2
        if dp + dm == n // 2:
            counts[n, r["quadrics"]] += 1
        else:
            counts["excess"] += 1
    assert counts == {(20, 35): 27, (32, 66): 2, "excess": 130}
    print("Quadratic models", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checks with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", action="store_true")
    parser.add_argument("--from-jsonl", nargs="+", type=Path)
    args = parser.parse_args()
    sign_slices()
    bidegree()
    jack_check()
    if args.catalogue or args.from_jsonl:
        catalogue(args.from_jsonl)
