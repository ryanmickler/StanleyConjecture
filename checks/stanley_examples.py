"""Exact finite checks for the Stanley diagram illustrations, 12 December 2026.

Run from the StanleyConjecture root after building StanleyConj.S6MicklerWindows.
    sage -python -B checks/stanley_examples.py
The two Jack window checks give finite evidence for the seven-parameter
conjecture. The general claim remains open.

Sources include Mickler, Hidden Structure of Jack Littlewood–Richardson
Coefficients, arXiv 2605.10608v1, (2), (3), (12)–(16) and (25), and
the local wall_factorization_2.tex of 7 December 2026, Examples 2.20 and 8.1.
The Macdonald pivot is Example 5 of arXiv 2606.17822v3. The rectangular
window is Example 1.16 of arXiv 2401.01582v3.
"""
import ast
from functools import lru_cache
from pathlib import Path

from sage.all import (
    QQ, Partition, Partitions, PolynomialRing, SymmetricFunctions, diagonal_matrix,
    matrix, prod, vector,
)

from mickler_windows import export_windows


def cells(shape):
    return [(r, c) for r, width in enumerate(shape) for c in range(width)]


def powers(shape, r, c, upper):
    arm = shape[r] - 1 - c
    leg = sum(width > c for width in shape[r + 1:])
    return arm + int(upper), leg + 1 - int(upper)


R = PolynomialRing(QQ, "alpha")
alpha = R.gen()
M = PolynomialRing(QQ, "q,t")
q, t = M.gens()
sym = SymmetricFunctions(QQ)
power = sym.powersum()
monomial = sym.monomial()


def jack(i, j):
    return i * alpha + j


def mac(i, j):
    return 1 - q**i * t**j


@lru_cache(maxsize=None)
def integral_jack(shape):
    """Recover J in the power sums and check its defining identities symbolically.

    Only monomials indexed by partitions dominated by the target are needed.
    The leading hook product and orthogonality to the strictly lower monomials
    determine the answer. A has their power-sum expansions as rows, starting
    with the target. B omits that first row.
    """
    lam = Partition(shape)
    n = sum(lam)
    basis = list(Partitions(n))
    lower = [rho for rho in basis if lam.dominates(rho)]
    assert lower[0] == lam
    expansions = [power(monomial[rho]).monomial_coefficients() for rho in lower]
    A = matrix(QQ, [[v.get(rho, 0) for rho in basis] for v in expansions])
    B = A[1:, :]
    diag = [rho.centralizer_size() * alpha**len(rho) for rho in basis]
    lead = prod(jack(*powers(shape, *cell, False)) for cell in cells(shape))
    # Interpolation proposes coefficients. The identities below check them over QQ[alpha].
    samples = []
    for s in range(1, n + 2):
        H = B * diagonal_matrix(QQ, [e(s) for e in diag]) * A.transpose()
        x = H[:, 1:].solve_right(-H.column(0) * lead(s))
        samples.append([lead(s)] + list(x))
    V = matrix(QQ, [[s**j for j in range(n + 1)] for s in range(1, n + 2)])
    W = V.solve_right(matrix(QQ, samples))
    coeffs = vector(R, [R(list(col)) for col in W.columns()])
    assert coeffs[0] == lead
    z = coeffs * A
    assert (B * vector(R, [w * c for w, c in zip(diag, z)])).is_zero()
    assert z[-1] == 1
    norm = lead * prod(jack(*powers(shape, *cell, True)) for cell in cells(shape))
    assert sum(c*c*w for c, w in zip(z, diag)) == norm
    return dict(zip(map(tuple, basis), z))


def jack_pairing(parts):
    f, g, h = map(integral_jack, map(tuple, parts))
    value = 0
    for x, u in f.items():
        for y, v in g.items():
            z = tuple(sorted(x + y, reverse=True))
            value += u*v*h[z]*Partition(z).centralizer_size()*alpha**len(z)
    return value


def vertical(mu, lam):
    """Vertical Jack Pieri coefficient in the P basis."""
    if len(mu) > len(lam):
        return R.zero()
    mu = list(mu) + [0]*(len(lam) - len(mu))
    if any(l - m not in (0, 1) for m, l in zip(mu, lam)):
        return R.zero()
    cols = {m for m, l in zip(mu, lam) if l > m}

    def b(p, r, c):
        return jack(*powers(p, r, c, False)) / jack(*powers(p, r, c, True))

    return prod(b(lam, r, c) / b(mu, r, c) for r, c in cells(mu)
                if lam[r] == mu[r] and c in cols)


def double_pieri(parts):
    """Expand P_nu = e_(|nu|-1) e_1 minus the vertical-strip correction."""
    mu, nu, lam = parts
    assert nu == [2] + [1]*(sum(nu) - 2)
    gp = -vertical([1]*(sum(nu) - 1), [1]*sum(nu)) * vertical(mu, lam)
    for i, length in enumerate(lam):
        if i+1 < len(lam) and lam[i+1] == length:
            continue
        mid = lam.copy()
        mid[i] -= 1
        if not mid[-1]:
            mid.pop()
        gp += vertical(mu, mid) * vertical(mid, lam)
    return gp * prod(jack(*powers(p, *cell, k == 2))
                     for k, p in enumerate(parts) for cell in cells(p))


def check_windows():
    terms, windows = export_windows(max_size=13)
    row_windows = {tuple(gaps): data for cols, (gaps, data) in windows if not cols}
    assert sorted(d for d, _ in terms) == [-2]*10 + [1]*15 + [7]
    examples = {
        (0, 0, 0, 0, 0, 0, 0): [[2, 1], [2, 1], [3, 2, 1]],
        (1, 0, 1, 1, 0, 1, 0): [[3, 2, 2, 1], [2, 1, 1, 1], [4, 3, 3, 1, 1, 1]],
    }
    for gaps, expected in examples.items():
        parts, (marks, ext) = row_windows[gaps]
        assert parts == expected
        assert [len(row) for row in marks] == [3, 3, 6]
        total = 0
        for d, states in terms:
            value = R(d)
            for k, part in enumerate(parts):
                choices = dict(zip(map(tuple, marks[k]), states[k], strict=True))
                choices.update({tuple(rc): u for rc, u in ext[k]})
                assert set(choices) == set(cells(part))
                for (r, c), u in choices.items():
                    value *= jack(*powers(part, r, c, u != (k == 2)))
            total += value
        assert total == double_pieri(parts) == jack_pairing(parts)
        exterior = prod(mac(*powers(p, r, c, u != (k == 2)))
                        for k, p in enumerate(parts) for (r, c), u in ext[k])
        if any(gaps):
            assert sum(map(len, ext)) == 14
            assert [[0, 1], False] in ext[2]
            assert powers(parts[2], 0, 1, True) == (3, 2)
            assert powers(parts[2], 0, 0, True) == (4, 5)
            assert exterior == ((1-q)**3*(1-q**2)*(1-t)*(1-t**2)**2*(1-t**3)**2
                                *(1-q**2*t)*(1-q**3*t**2)*(1-q*t**3)**2*(1-q**3*t**3))
        else:
            assert exterior == 1
        print("Row window", gaps, "passed both Jack checks", total.factor())


def product(parts, words, hook):
    """Here the letters describe hooks in the pairing, after the output flip."""
    return prod(hook(*powers(p, *c, u == "U")) for p, word in zip(parts, words, strict=True)
                for c, u in zip(cells(p), word, strict=True))


def check_small_examples():
    six = ([1], [2], [2,1])
    state = ("U", "UL", "LLU")
    G = product(six, state, mac)
    assert G == (1-q)**2*(1-t)**2*(1-q**2)*(1-q*t**2)
    assert product(six, state, jack) == jack_pairing(six) == 2*alpha**3*(alpha+2)
    a, g = PolynomialRing(QQ, "a,g").gens()
    assert G(1+a*g, 1+g) == g**6*a**3*(2+a*g)*(a+2+(1+2*a)*g+a*g**2)
    pivot = ([2,1], [2,1], [2,2,1,1])
    words = ("UUU", "UUU", "LLLLLL")
    G22 = product(pivot, words, mac)
    J22 = product(pivot, words, jack)
    assert J22 == jack_pairing(pivot) == 4*alpha**4*(1+2*alpha)**2*(3+alpha)*(4+alpha)
    assert G22 == (t+1)**2*(t-1)**4*(q-1)**4*(q**2*t-1)**2*(q*t**3-1)*(q*t**4-1)
    # The same compact numerator as the direct Macdonald sum at the base triple.
    raw = (Path(__file__).resolve().parents[1] / "StanleyConj/S6DirectStanleySum.lean").read_text()
    raw = raw.split("private def baseNumerator", 1)[1].split(":=", 1)[1]
    N = ast.literal_eval(raw.split("private def baseValue", 1)[0].strip())
    G32 = (1-q)**4*(1-t)**4*(1-q*t**2)*(1-q**2*t)*sum(d*q**i*t**j for i, j, d in N)
    J32 = jack_pairing(([2,1], [2,1], [3,2,1]))
    assert J32 == 6*alpha**4*(alpha+2)*(1+2*alpha)*(2+11*alpha+2*alpha**2)
    assert (t**3*G32-G22) % (1-q**2*t**3) == 0
    assert J32-J22 == 2*alpha**4*(1+2*alpha)*(3+2*alpha)*(alpha**2+6*alpha-4)
    assert J32(-QQ(3)/2) == J22(-QQ(3)/2) == QQ(1215)/4
    normalized, remainder = G32(1+a*g, 1+g).quo_rem(g**12)
    assert remainder == 0 and normalized(a, 0) == J32(a)
    schur = sym.schur()
    cases = [([2,1,1,1,1], 0), ([2,2,1,1], 1), ([3,2,1], 2), ([4,2], 1), ([5,1], 0)]
    for lam, c in cases:
        assert (schur([2,1])**2).coefficient(Partition(lam)) == c
    print("Six hooks, normalized specialization, both pivot congruences and five Schur cases passed")


def check_rectangle():
    """Compare the two coefficients after applying the exterior hook ratio."""
    mu, nu, lam = [4, 2, 2, 1, 1], [2, 1, 1], [4, 3, 3, 3, 1]

    def coefficient(p, target):
        norm = prod(jack(*powers(target, r, c, upper))
                    for r, c in cells(target) for upper in (False, True))
        return jack_pairing((p, nu, target)) / norm

    def outside(p):
        left = prod(jack(*powers(p, r, 0, False)) for r in (1, 2, 3))
        below = prod(jack(*powers(p, 0, c, True)) for c in (1, 2))
        return left * below

    left = 2 * (alpha + 4) * (alpha + 3) / ((2*alpha + 4) * (2*alpha + 3) * (2*alpha + 2))
    below = (3*alpha + 2) * 2*alpha / ((3*alpha + 3) * (2*alpha + 3))
    assert outside(mu) / outside(lam) == left * below
    assert coefficient(mu, lam) == left * below * coefficient([1, 1], [2, 2, 2])
    print("Rectangular window passed")


if __name__ == "__main__":
    check_small_examples()
    check_windows()
    check_rectangle()
