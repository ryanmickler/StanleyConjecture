"""Exact regression checks. Run sage -python -B checks/gsg_examples.py."""

import sys
from pathlib import Path

from sage.all import (
    CyclicPermutationGroup,
    DihedralGroup,
    PermutationGroup,
    QQ,
    SymmetricGroup,
    matrix,
    vector,
)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import Diagonal, analyze, echelon, substitute, weyl
from gsg_jets import model
from gsg_search import explicit

ROOT = Path(__file__).resolve().parents[1]


def test_lifts(Q, D, G):
    """Check each constructed lift directly in the original quadratic row space."""
    n = D.n
    for g in G.gens():
        perm = [int(g(i + 1)) - 1 for i in range(n)]
        s = D.lift(perm, construct=True)
        A = matrix(QQ, n, n, {(i, j): s[i] for i, j in enumerate(perm)})
        assert A.is_invertible() and echelon(substitute(Q.values(), A)) == Q


def test_coefficients():
    """Four pairs give a projective cross-ratio that is invisible to the graph."""
    Q = echelon(
        [
            {(2 * i, 2 * i + 1): a for i, a in enumerate(row) if a}
            for row in ((1, 1, 1, 1), (0, 1, 2, 4))
        ]
    )
    D = Diagonal(8, Q)
    G, upper = weyl(D)
    assert (upper, G.order()) == (384, 64)
    test_lifts(Q, D, G)
    repeated = Diagonal(2, echelon([{(0, 0): 1, (1, 1): 2}]))
    assert repeated.torsion == [2]
    try:
        weyl(repeated)
    except ValueError as exc:
        assert "separate" in str(exc)
    else:
        raise AssertionError("Repeated weights must stop the Weyl calculation")


def hexagon(L, W, G):
    """Prove the signed hexagon description by the action on opposite Lie weights."""
    n = W.nrows()
    roots = set()
    for A in L:
        weights = {tuple(W[j] - W[i]) for i, j in A.dict()}
        assert len(weights) == 1
        roots.update(weights)
    positive = sorted(
        r for r in roots if r > tuple(-i for i in r) and tuple(-i for i in r) in roots
    )
    assert len(positive) == 6
    pairs = positive + [tuple(-i for i in r) for r in positive]
    signed = []
    for g in G.gens():
        permuted = W.matrix_from_rows([int(g(i + 1)) - 1 for i in range(n)])
        action = W.change_ring(QQ).solve_right(permuted)
        signed.append([pairs.index(tuple(vector(r) * action)) + 1 for r in pairs])
    image = PermutationGroup(signed)
    unsigned = PermutationGroup([[(j - 1) % 6 + 1 for j in h[:6]] for h in signed])
    assert unsigned.is_isomorphic(DihedralGroup(6))
    assert any(g.order() == 6 and len(g.cycle_tuples()) == 1 for g in unsigned)
    # The kernel has order 64 inside the sign changes of six pairs. Hence
    # all sign changes occur, and the image is the full inverse image.
    assert image.order() == G.order() == 2**6 * unsigned.order()


def check(source, expected):
    data, w, _, Q = explicit(source) if isinstance(source, Path) else model(source)
    _, F, L, D, G, upper = analyze(len(w), Q, w)
    actual = (
        len(w),
        len(Q),
        len(L),
        D.weights.ncols(),
        G.order(),
        sorted(map(len, G.orbits())),
    )
    assert actual == expected, (source, actual)
    assert upper == G.order() and not D.torsion
    test_lifts(F, D, G)
    if G.order() == 768:
        hexagon(L, D.weights, G)
    if G.order() == 1440:
        assert G.is_isomorphic(
            SymmetricGroup(6).direct_product(CyclicPermutationGroup(2), maps=False)
        )
    print(source, actual, "verified", flush=True)


if __name__ == "__main__":
    test_coefficients()
    check(ROOT / "checks/case2_weyl_data.json", (32, 66, 67, 7, 23040, [32]))
    check(((3, 2, 1), (2, 2), (4, 3, 2, 1)), (32, 66, 67, 7, 23040, [32]))
    check(((2, 1), (2, 1), (3, 2, 1)), (20, 35, 36, 6, 1440, [20]))
    check(((4, 2), (4, 2), (6, 4, 2)), (42, 91, 114, 8, 1440, [1, 1, 20, 20]))
    for out in [(5, 4, 2, 1), (5, 3, 2, 1, 1), (4, 3, 2, 2, 1)]:
        check(((3, 2, 1), (3, 2, 1), out), (40, 119, 169, 10, 768, [12, 12, 16]))
    check(
        ((2, 2, 1, 1), (3, 2, 1, 1), (4, 3, 2, 2, 1, 1)),
        (46, 126, 165, 9, 192, [1, 1, 2, 2, 12, 12, 16]),
    )
    check(
        ((3, 2, 1, 1), (3, 2, 1, 1), (5, 3, 2, 2, 1, 1)),
        (48, 145, 207, 10, 96, [1, 1, 3, 3, 8, 8, 12, 12]),
    )
