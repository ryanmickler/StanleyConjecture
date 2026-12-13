"""Certify the scheme tangent cones of Y_4 and Y_5 over the rationals.

Run sage -python -B checks/gsg_strip_cones.py. See notes/geometric_symmetries/symmetry_groups.md
for the use of the vertical-strip theorem and the group action.
"""

from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from sage.all import QQ, PolynomialRing, TermOrder, identity_matrix, matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import Diagonal, echelon, lie, weyl
from gsg_catalogue import selected, strip_columns
from gsg_search import compute
from gsg_groups import conjugacy, presentation


def ideals(n, lowest=False):
    """Lift the proposed quadrics of the cone to equations on the graph closure."""
    weights = [6 - n] + [2] * (n * n) + [1] * (n * n) + [n - 3]
    R = PolynomialRing(
        QQ,
        "u",
        len(weights),
        order=TermOrder(
            "wdegrevlex", [2 * k - 1 for k in weights] if lowest else weights
        ),
    )
    u = R.gens()
    a, b = u[0], u[-1]
    A = matrix(R, n, n, u[1 : 1 + n * n])
    B = matrix(R, n, n, u[1 + n * n : -1])
    S = a * b * identity_matrix(R, n)
    common = (A * B + S).list() + (B * A + S).list()
    base = common + (b * A - B.adjugate()).list()
    cone = common + (b * A).list()
    for i, j in combinations(range(n), 2):
        for k, h in combinations(range(n), 2):
            rows = [x for x in range(n) if x not in (k, h)]
            cols = [x for x in range(n) if x not in (i, j)]
            m = A[i, k] * A[j, h] - A[i, h] * A[j, k]
            base.append(
                m
                + (-1) ** (i + j + k + h)
                * a
                * B.matrix_from_rows_and_columns(rows, cols).det()
            )
            cone.append(m)
    for f in base + cone:
        assert len({sum(i * j for i, j in zip(e, weights)) for e in f.dict()}) == 1
    return R.ideal(base), R.ideal(cone)


def leading(ideal):
    """Return the exponent vectors of a Gröbner basis's leading terms."""
    basis = ideal.groebner_basis(algorithm="libsingular:std")
    assert ideal.ring().ideal(basis).basis_is_groebner()
    return {tuple(g.lm().exponents()[0]) for g in basis}


def certify(n):
    """Check regularity of b, compare graded dimensions and identify the stabilizer."""
    base, _ = ideals(n)
    initial = leading(base)
    assert all(e[-1] == 0 for e in initial)
    # For homogeneous polynomials the modified weight ranks the terms
    # of least ordinary degree first. Use the same order for both ideals.
    base, cone = ideals(n, True)
    standard = leading(base)
    assert standard == leading(cone)
    print(
        n,
        "regularity and matching initial ideals",
        len(initial),
        len(standard),
        flush=True,
    )

    def quadric(f):
        row = {}
        for e, c in f.dict().items():
            i, j = [i for i, p in enumerate(e) for _ in range(p)]
            row[i, j] = c
        return row

    Q = echelon(quadric(f) for f in cone.gens())
    d = 2 * n * n + 2
    D = Diagonal(d, Q)
    assert not D.torsion and D.weights.ncols() == 2 * n + 1
    G, _ = weyl(D)
    dim = len(lie(d, Q))
    q, expected, order = {4: (83, 101, 1152), 5: (174, 201, 28800)}[n]
    assert (len(Q), dim, G.order()) == (q, expected, order)
    # The substitution is checked on both quadratic row spaces.
    natural = dict(
        coordinates=d,
        gwg_order=order,
        forms=[
            dict(terms=[[str(c), i, j] for (i, j), c in f.items()]) for f in Q.values()
        ],
    )
    staircase = (
        tuple([2] + [1] * (n - 2)),
        tuple(range(n - 1, 0, -1)),
        tuple(range(n, 0, -1)),
    )
    rep = compute(staircase, details=True)
    assert rep["coordinates"] == d and rep["quadrics"] == q
    conjugacy(presentation(natural), presentation(rep))
    print(n, "scheme stabilizer dimension", dim, "Weyl order", order, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    for n in (4, 5):
        certify(n)
    counts = Counter(strip_columns(t) for t in selected())
    assert counts[4] == 6 and counts[5] == 1
    print("Six four-column triples and one five-column triple")
