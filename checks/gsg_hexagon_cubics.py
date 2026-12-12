"""Test the radical and order-three initial forms in the signed hexagon examples.

Run sage -python -B checks/gsg_hexagon_cubics.py. The test concerns only
the given equations and their linear eliminations through order three.
"""

from pathlib import Path
import sys

from sage.all import QQ, PolynomialRing

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import echelon, linear_data, weyl, analyze
from gsg_jets import Chart, equations, model, symplectic
from gsg_alternating_cone import linear_space, reduced_cubics


def hexagon(out):
    """Check the span of cubic restrictions and return the split quadratic ideal."""
    triple = ((3, 2, 1), (3, 2, 1), out)
    data, w, S, forms = model(triple)
    assert (len(w), len(forms), data["extra_linear"]) == (40, 119, 0)
    # Work in a weight basis to keep the cubic reduction sparse.
    change, forms, L, D = linear_data(40, forms, w)
    S = S * change
    weights = []
    charts = [Chart(p, weights, order=3) for p in triple]
    rows = [f for f in equations(*charts) if f]
    assert all(() not in f for f in rows)
    tangent = linear_space(rows, len(weights))
    assert tangent.ncols() == 44 and tangent.augment(S).rank() == 44
    omega = symplectic(charts, len(weights))
    assert (S.transpose() * omega * S).rank() == 40
    basis = echelon(
        {(-1,) * (3 - len(m)) + m: QQ(c) for m, c in f.items()} for f in rows
    )
    multiples = echelon(
        {tuple(sorted((i,) + m)): c for m, c in f.items()}
        for f in forms.values()
        for i in range(40)
    )
    relations = echelon(reduced_cubics(basis, tangent, S, multiples))
    new = {p: f for p, f in relations.items() if p[0] != -1}
    print(
        out,
        "quadrics",
        len(relations) - len(new),
        "multiples",
        len(multiples),
        "new",
        len(new),
        flush=True,
    )
    assert len(relations) == 85 and len(multiples) == 3772 and not new
    assert len(L) == 169 and D.weights.ncols() == 10 and not D.torsion
    return forms, weyl(D)[0]


def invariants(ideal):
    """Dimension, degree and a squarefree leading-ideal test for the radical."""
    G = ideal.groebner_basis(algorithm="libsingular:std")
    J = ideal.ring().ideal([g.lm() for g in G])
    H = J.hilbert_series(algorithm="singular")
    return (
        J.dimension(),
        abs(H.numerator()(1)),
        all(max(f.lm().exponents()[0]) == 1 for f in G),
    )


def check_radical(F, G):
    """Find a nilpotent quadric and check the ideal obtained by adding it."""
    R = PolynomialRing(QQ, "x", 40)
    x = R.gens()
    ideal = R.ideal(
        [sum(c * x[i] * x[j] for (i, j), c in f.items()) for f in F.values()]
    )
    edges = {m for m, f in F.items() if len(f) == 1}
    vertices = sorted(set(i for m in edges for i in m))
    assert len(edges) == 48 and len(vertices) == 12 and G.order() == 768
    assert invariants(ideal)[:2] == (20, 372)
    # The 48 monomials form a complete tripartite graph. Intersect
    # colon ideals to look for a common annihilated class of degree two.
    blocks = {
        tuple(j for j in vertices if tuple(sorted((i, j))) not in edges)
        for i in vertices
    }
    assert len(blocks) == 3 and all(len(b) == 4 for b in blocks)
    assert set().union(*blocks) == set(vertices)
    H = ideal.quotient(R.ideal([x[i] for i in vertices]))
    u = next(g for g in H.groebner_basis() if g.degree() == 2 and g not in ideal)
    assert u.is_homogeneous() and u * u in ideal
    J = ideal + R.ideal([u])
    print("extra quadric", u, flush=True)
    assert invariants(J) == (20, 336, True)
    ann = ideal + R.ideal([x[i] for i in vertices])
    assert ideal.quotient(R.ideal([u])) == ann
    assert invariants(ann) == (20, 36, True)
    extra = {
        tuple(i for i, n in enumerate(e) for _ in range(n)): c
        for e, c in u.dict().items()
    }
    Q = echelon(list(F.values()) + [extra])
    _, _, L, D, W, upper = analyze(40, Q)
    assert len(Q) == 120 and len(L) == 169
    assert D.weights.ncols() == 10 and not D.torsion
    assert upper == W.order() == 768 and W == G
    print("degrees 372 and 336, same stabilizer and Weyl group", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checks with assertions enabled")
    for out in [(5, 4, 2, 1), (4, 3, 2, 2, 1), (5, 3, 2, 1, 1)]:
        check_radical(*hexagon(out))
