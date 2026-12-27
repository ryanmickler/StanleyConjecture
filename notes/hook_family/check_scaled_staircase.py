"""Exact check of the staircase example in scaled_dilation.md without circular facets.

From the repository root run sage -python -B notes/hook_family/check_scaled_staircase.py.
Take p=3 and a=b=1. Compute a Groebner basis of AB=BA=0, rank A<=1, rank B<=1 in the
degree reverse lexicographic order and the multigraded K-polynomial of its initial ideal.
Compare (2) of scaled_dilation.md at u=1 with the Macdonald coefficient of
((2,1),(2,1);(3,2,1)), and check the lowest power of u and the expansion (1).
"""

from collections import Counter
from functools import lru_cache

from sage.all import QQ, FractionField, PolynomialRing, SymmetricFunctions, matrix

P, A_RANK, B_RANK = 3, 1, 1
SITES = 2 * P**2
ZERO = (0,) * (2 * P + 1)


def initial_ideal():
    """Exponents of the leading monomials. The entries of A come first."""
    ring = PolynomialRing(QQ, "z", SITES, order="degrevlex")
    a = matrix(ring, P, P, ring.gens()[:P**2])
    b = matrix(ring, P, P, ring.gens()[P**2:])
    equations = (a * b).list() + (b * a).list() + a.minors(A_RANK + 1) + b.minors(B_RANK + 1)
    basis = ring.ideal(equations).groebner_basis()
    return [tuple(f.lm().exponents()[0]) for f in basis]


def characters():
    """Powers of X_0,Y_0,X_1,Y_1,...,beta in the characters X_j/Y_i and beta Y_i/X_j."""
    result = []
    for sign, last in [(1, 0), (-1, 1)]:
        for m in range(P):
            for n in range(P):
                # Entry (m,n) of A is X_n/Y_m and entry (m,n) of B is beta Y_n/X_m.
                x, y = (n, m) if sign == 1 else (m, n)
                v = list(ZERO)
                v[2 * x], v[2 * y + 1], v[-1] = sign, -sign, last
                result.append(tuple(v))
    return result


CHARACTERS = characters()


def multiply(terms, power, sign=1):
    return Counter({tuple(x + y for x, y in zip(k, power)): sign * c for k, c in terms.items()})


def minimal(monomials):
    result = []
    for m in sorted(set(monomials), key=sum):
        if not any(all(x <= y for x, y in zip(k, m)) for k in result):
            result.append(m)
    return tuple(sorted(result))


@lru_cache(None)
def k_polynomial(ideal):
    """Numerator of the multigraded Hilbert series, by adding or dividing out one variable."""
    if any(not any(m) for m in ideal):
        return Counter()
    counts = [sum(1 for m in ideal if m[i]) for i in range(SITES)]
    i = max(range(SITES), key=counts.__getitem__)
    result = Counter({ZERO: 1})
    if counts[i] <= 1:  # The generators involve disjoint sets of variables.
        for m in ideal:
            power = tuple(sum(m[k] * CHARACTERS[k][t] for k in range(SITES)) for t in range(len(ZERO)))
            extra = multiply(result, power, -1)
            result = Counter(result)
            for k, c in extra.items():
                result[k] += c
        return result
    unit = tuple(int(k == i) for k in range(SITES))
    added = minimal([m for m in ideal if not m[i]] + [unit])
    divided = minimal([tuple(x - int(k == i and x > 0) for k, x in enumerate(m)) for m in ideal])
    result = Counter(k_polynomial(added))
    for k, c in multiply(k_polynomial(divided), CHARACTERS[i]).items():
        result[k] += c
    return Counter({k: c for k, c in result.items() if c})


def ratios(power):
    """Rewrite powers of the nodes as powers of R_0,...,R_(2p-2),beta."""
    sums, total = [], 0
    for x in power[:-1]:
        total += x
        sums.append(total)
    assert sums.pop() == 0
    return tuple(sums) + (power[-1],)


def check_staircase(terms):
    ring = PolynomialRing(QQ, "q,s,u")
    q, s, u = ring.gens()
    f = ring.fraction_field()
    big_q, big_s, t = f(u * q), f(s), f(s * u)
    size, c, d = 6, 2, 10
    total = f(0)
    for power, coefficient in terms.items():
        r = ratios(power)
        total += coefficient * big_q**sum(r[0:-1:2]) * big_s**sum(r[1:-1:2]) * (big_q / big_s)**r[-1]
    # The normals are the arm and leg directions u q and u/t of the hook.
    value = ring((-1)**size * q**c * t**d * (1 - u * q) * (1 - u / t) * total)

    base = FractionField(QQ["q,t"])
    x, y = base.gens()
    j = SymmetricFunctions(base).macdonald(q=x, t=y).J()
    coefficient = (j[2, 1] * j[2, 1]).coefficient([3, 2, 1]) * j[3, 2, 1].scalar_qt(j[3, 2, 1], x, y)
    macdonald = f(coefficient.numerator()(q, s)) / f(coefficient.denominator()(q, s))
    assert f(value.subs({u: 1})) == macdonald

    lowest = min(m[2] for m in value.exponents())
    assert lowest == size + (A_RANK + 1) * B_RANK == 8
    assert value.subs({q: 0, s: 0}) == 2 * u**lowest
    shifted = ring(value / u**lowest)(q + 1, s + 1, u + 1)
    assert min(sum(m) for m in shifted.exponents()) == 2 * size
    assert all(z >= 0 for z in shifted.coefficients())
    print("Macdonald coefficient at u=1, lowest power 8, value 2u^8, nonnegative expansion of order 12")


if __name__ == "__main__":
    check_staircase(k_polynomial(minimal(initial_ideal())))
