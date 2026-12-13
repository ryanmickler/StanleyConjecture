"""Exact checks for the tangent cones with geometric Weyl group S7.

Run sage -python -B checks/gsg_alternating_cone.py. The proof in
notes/geometric_symmetries/alternating_tangent_cone.md explains why these finite checks suffice.
All indices in this file are zero-based. The first 21 variables belong
to A, the others to B, in lexicographic order on pairs.
"""

from itertools import combinations
from pathlib import Path
import sys

from sage.all import QQ, PolynomialRing, TermOrder, matrix, prod

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import echelon, quotient, substitute
from gsg_jets import Chart, accumulate, close, equations, mul, symplectic
from gsg_alternating import alternating, alternating_section

PAIRS = list(combinations(range(7), 2))


def pfaffian(indices):
    """Expand the Pfaffian on these indices of B along the first row."""
    if not indices:
        return {(): 1}
    terms = {}
    for k in range(1, len(indices)):
        i = 21 + PAIRS.index((indices[0], indices[k]))
        for tail, c in pfaffian(indices[1:k] + indices[k + 1 :]).items():
            terms[(i,) + tail] = (-1) ** (k + 1) * c
    return terms


def prime_check(quadrics, cubics):
    """Check regularity of the first A entry and compute the Hilbert numerator."""
    # The first entry has a small weight to prefer terms avoiding it.
    weights = [100 + (j - i) * (7 - j + i) for i, j in PAIRS] * 2
    weights[0] = 1
    R = PolynomialRing(QQ, "z", 42, order=TermOrder("wdegrevlex", weights))
    x = R.gens()
    generators = [
        sum(c * prod(x[i] for i in m) for m, c in f.items()) for f in quadrics + cubics
    ]
    G = R.ideal(generators).groebner_basis(algorithm="libsingular:std")
    assert R.ideal(G).basis_is_groebner()
    exps = [f.lm().exponents()[0] for f in G]
    assert all(e[0] == 0 for e in exps)
    # Return to the ordinary total grading for the Hilbert series.
    S = PolynomialRing(QQ, "y", 42)
    initial = S.ideal([prod(y**v for y, v in zip(S.gens(), e) if v) for e in exps])
    H = initial.hilbert_series(algorithm="singular")
    t = H.parent().gen()
    h = [1, 21, 147, 441, 631, 441, 147, 21, 1]
    assert H * (1 - t) ** 21 == sum(c * t**i for i, c in enumerate(h))
    print(
        f"{len(G)} leading monomials, none divisible by A[0,1], degree {sum(h)}",
        flush=True,
    )


def grid_check(triple):
    """Give split points degenerating simultaneously to the three monomial ideals."""
    xs = [6, 9, 0, 2, 4, 3, 5, 1]
    ys = [7, 5, 3, 4, 1, 2, 8, 0]
    points = [
        (xs[h + i], ys[h + j])
        for h, shape in zip((0, 4), triple[:2])
        for j, width in enumerate(shape)
        for i in range(width)
    ]
    assert len(set(points)) == len(points) == 15
    powers = [(i, j) for i in range(5) for j in range(5 - i)]
    det = matrix(QQ, [[x**i * y**j for i, j in powers] for x, y in points]).det()
    assert det != 0
    return det


def linear_space(rows, n):
    """The kernel of all linear parts of equations in n border parameters."""
    linear = [{m: QQ(c) for m, c in f.items() if len(m) == 1} for f in rows]
    return quotient(n, [f for f in linear if f])[0]


def reduced_cubics(basis, tangent, section, multiples):
    """Cancel order two on the entire linear space before retaining order three.

    The input rows have keys padded on the left with -1. The curvature of
    the linear pivots contributes to the cubic part of every quadratic.
    It suffices to compute that part on the section of the vertex quotient.
    """
    u = [{(j,): c for j, c in row.dict().items()} for row in section.rows()]
    correction = [{} for _ in u]
    for p, f in basis.items():
        if p[1] == -1:
            # Each solved coordinate has the negative quadratic tail of
            # its pivot row as its order-two correction.
            for (i, j, k), c in f.items():
                if i == -1 and j != -1:
                    accumulate(correction[p[2]], mul(u[j], u[k]), -c)
    for p, f in basis.items():
        if p[1] == -1:
            continue
        quad = {(j, k): c for (i, j, k), c in f.items() if i == -1}
        q = next(substitute([quad], tangent))
        cubic = {}
        for (i, j, k), c in f.items():
            if i == -1:
                accumulate(cubic, mul(u[j], correction[k], 3), c)
                accumulate(cubic, mul(correction[j], u[k], 3), c)
            else:
                accumulate(cubic, mul(mul(u[i], u[j]), u[k], 3), c)
        # Reduced rows contain no other pivots, so one pass suffices.
        for m in sorted(cubic.keys() & multiples.keys()):
            accumulate(cubic, multiples[m], -cubic[m])
        yield {(-1,) + m: c for m, c in q.items()} | cubic


def plane_weights(weights, section, tangent, omega):
    """Read the seven parameters and the nine vertex characters from the section."""

    def characters(M):
        out = []
        for v in M.columns():
            values = {weights[i] for i in v.dict()}
            assert len(values) == 1
            out.append(values.pop())
        return out

    form = section.transpose() * omega * section
    # In alternating coordinates the form pairs corresponding A and B entries.
    assert form[0, 21] and len(form.dict()) == 42
    assert all(form[i, i + 21] == form[0, 21] for i in range(21))
    chars = characters(section)
    a = dict(zip(PAIRS, chars[:21]))
    first = QQ(a[0, 1][0] + a[0, 2][0] - a[1, 2][0]) / 2
    s = [first] + [a[0, i][0] - first for i in range(1, 7)]
    for k, (i, j) in enumerate(PAIRS):
        u = s[i] + s[j]
        assert chars[k] == (u, 1 - u) and chars[k + 21] == (1 - u, u)
    restricted = tangent.transpose() * omega * tangent
    radical = tangent * restricted.right_kernel().basis_matrix().transpose()
    assert radical.ncols() == 9 and radical.augment(section).rank() == 51
    return sorted(2 * x for x in s), sorted(characters(radical))


def check_cone(nu, multiples, cubics):
    """Check the fixed point, the symplectic chart, and the cubic row space."""
    triple = ((3, 2, 2), nu, (5, 4, 3, 2, 1))
    determinant = grid_check(triple)
    section = alternating_section(nu)
    weights = []
    charts = [Chart(shape, weights, order=3) for shape in triple]
    n = len(weights)
    ambient = linear_space((f for chart in charts for f in chart.commuting()), n)
    omega = symplectic(charts, n)
    assert ambient.ncols() == (ambient.transpose() * omega * ambient).rank() == 60

    rows = [f for f in equations(*charts) if f]
    assert all(() not in f for f in rows)
    tangent = linear_space(rows, n)
    assert tangent.ncols() == 51
    assert tangent.augment(section).rank() == 51
    params, vertex = plane_weights(weights, section, tangent, omega)
    basis = echelon(
        {(-1,) * (3 - len(m)) + m: QQ(c) for m, c in f.items()} for f in rows
    )
    # Check the closure directly on this section, independently of the
    # splitting algorithm used to discover the alternating matrices.
    raw = [
        {(j, k): c for (i, j, k), c in f.items() if i == -1}
        for p, f in basis.items()
        if p[0] == -1 and p[1] != -1
    ]
    quadrics = echelon(substitute(raw, section))
    assert len(quadrics) == 44
    assert (
        close(quadrics, (section.transpose() * omega * section).inverse())
        == alternating()
    )
    relations = echelon(reduced_cubics(basis, tangent, section, multiples))
    new = {p: f for p, f in relations.items() if p[0] != -1}
    assert len(relations) - len(new) == 44
    assert len(new) == 7 and new == echelon(cubics)
    print(
        f"{nu} grid determinant {determinant}, 7 cubic Pfaffians verified, GWG S7",
        flush=True,
    )

    print("   doubled parameters", params, "vertex weights", vertex, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checks with assertions enabled")
    quadrics = list(alternating().values())
    cubics = [pfaffian(v) for v in combinations(range(7), 6)]
    assert len(quadrics) == 84
    prime_check(quadrics, cubics)
    multiples = echelon(
        {tuple(sorted((i,) + m)): c for m, c in f.items()}
        for f in quadrics
        for i in range(42)
    )
    assert len(multiples) == 3087
    for nu in [(4, 2, 2), (3, 3, 2), (3, 3, 1, 1)]:
        check_cone(nu, multiples, cubics)
