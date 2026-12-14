"""Prove the quadratic descriptions of the 29 selected LR-two tangent cones.

Run sage -python -B checks/gsg_lr_two_cones.py. The proof using the
certificates below is in notes/geometric_symmetries/quadratic_models.md.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

from sage.all import QQ, PolynomialRing, matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import echelon, quotient
from gsg_jets import Chart, symplectic
from gsg_search import candidates, coefficient, compute


def weights(points, chart):
    """Find positive scalings giving this chart's monomial ideal as limit."""

    def evaluate(powers):
        return matrix(QQ, [[x**i * y**j for i, j in powers] for x, y in points])

    basis = evaluate(chart.boxes)
    if not basis.det():
        return set()
    C = basis.inverse() * evaluate(chart.border)
    deltas = {
        (chart.border[j][0] - chart.boxes[i][0], chart.border[j][1] - chart.boxes[i][1])
        for i, j in C.dict()
    }
    return {
        (a, b)
        for a, b in product(range(1, 13), repeat=2)
        if all(a * i + b * j > 0 for i, j in deltas)
    }


def witness(t):
    """Certify smoothness of the ambient chart and membership in the graph closure."""
    variables = []
    A, B, C = charts = [Chart(p, variables) for p in t]
    equations = [
        {m: QQ(c) for m, c in f.items() if len(m) == 1}
        for chart in charts
        for f in chart.commuting()
    ]
    tangent = quotient(len(variables), [f for f in equations if f])[0]
    omega = symplectic(charts, len(variables))
    assert (
        tangent.ncols()
        == (tangent.transpose() * omega * tangent).rank()
        == 4 * sum(t[2])
    )
    P = C.boxes
    out = weights(P, C)
    for subset in combinations(range(len(P)), sum(t[0])):
        w = out & weights([P[i] for i in subset], A)
        if not w:
            continue
        w &= weights([p for i, p in enumerate(P) if i not in subset], B)
        if w:
            return subset, min(w)
    raise AssertionError(f"No split grid found at {t}")


def prime_chart(record):
    """Certify a regular coordinate whose unit slice is a polynomial ring."""
    n = record["coordinates"]
    assert n in (20, 32)
    R = PolynomialRing(QQ, "x", n)
    x = R.gens()
    forms = [{(i, j): QQ(c) for c, i, j in row["terms"]} for row in record["forms"]]
    Q = [sum(c * x[i] * x[j] for (i, j), c in f.items()) for f in forms]
    G = R.ideal(Q).groebner_basis(algorithm="libsingular:std")
    assert R.ideal(G).basis_is_groebner()
    leading = [g.lm().exponents()[0] for g in G]
    J = R.ideal([g.lm() for g in G])
    H = J.hilbert_series(algorithm="singular")
    assert J.dimension() == n // 2
    assert abs(H.numerator()(1)) == {20: 42, 32: 286}[n]
    for i, a in enumerate(x):
        if any(e[i] for e in leading):
            continue
        # Pivot first on all terms involving a, then set a = 1.
        F = echelon(
            {tuple(sorted(((j - i) % n, (k - i) % n))): c for (j, k), c in f.items()}
            for f in forms
        )
        u = x[i:] + x[:i]
        assert (0, 0) not in F
        tails = {
            u[k]: -sum(c * u[j] * u[h] for (j, h), c in f.items() if j)
            for (p, k), f in F.items()
            if p == 0
        }
        if len(tails) != n // 2:
            continue
        solved = {a: R.one()}
        while set(tails) - set(solved):
            new = {
                v
                for v in set(tails) - set(solved)
                if set(tails[v].variables()) & set(tails) <= set(solved)
            }
            if not new:
                break
            for v in new:
                solved[v] = tails[v].subs(solved)
        if set(tails) <= set(solved):
            assert all(g.subs(solved) == 0 for g in Q)
            assert all(not (set(f.variables()) & set(solved)) for f in solved.values())
            return i
    raise AssertionError("No polynomial chart at a regular variable")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    counts = Counter()
    for t in candidates(6, 12, 2):
        if coefficient(t) != 2:
            continue
        grid = witness(t)
        record = compute(t, details=True)
        n = record["coordinates"]
        assert n // 2 + record["vertex_dim"] == 2 * sum(t[2])
        print(t, "grid", grid, "chart", prime_chart(record), flush=True)
        counts[n] += 1
    assert counts == {20: 27, 32: 2}
    print("Verified 29 full quadratic cones")
