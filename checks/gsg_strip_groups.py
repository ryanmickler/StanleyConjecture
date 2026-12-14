"""Check the stabilizers of the uniform strip ideals over the rationals.

Run sage -python -B checks/gsg_strip_groups.py. The proof that these
quadrics define the full tangent cones for every n >= 4 is in
notes/geometric_symmetries/hook_matrix_cone.md. This regression checks the groups for 4 <= n <= 7.
"""

from itertools import combinations, product
from pathlib import Path
import sys

from sage.all import QQ, binomial, factorial

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import Diagonal, echelon, lie, weyl


def equations(n):
    """Generate the homogeneous quadrics with coordinate order a,A,B,b."""
    a, b = 0, 2 * n * n + 1

    def x(i, j):
        return 1 + n * i + j

    def y(i, j):
        return 1 + n * n + n * i + j

    def pair(i, j):
        return tuple(sorted((i, j)))

    for i, j in product(range(n), repeat=2):
        yield {(x(i, j), b): 1}
        ab = {(a, b): 1} if i == j else {}
        yield ab | {(x(i, k), y(k, j)): 1 for k in range(n)}
        yield ab | {(x(k, j), y(i, k)): 1 for k in range(n)}
    for i, k in combinations(range(n), 2):
        for j, h in combinations(range(n), 2):
            yield {pair(x(i, j), x(k, h)): 1, pair(x(i, h), x(k, j)): -1}


def check(n):
    """Compare the Lie dimension, torus and normalizer with the theorem."""
    d = 2 * n * n + 2
    Q = echelon({m: QQ(v) for m, v in f.items()} for f in equations(n))
    assert len(Q) == 3 * n * n - 1 + binomial(n, 2) ** 2
    D = Diagonal(d, Q)
    assert not D.torsion and D.weights.ncols() == 2 * n + 1
    G, _ = weyl(D)
    assert G.order() == 2 * factorial(n) ** 2
    dim = len(lie(d, Q))
    assert dim == 4 * n * n + 1 + binomial(n, 2) ** 2

    assert sorted(map(len, G.orbits())) == [1, 1, n * n, n * n]
    print(
        n,
        "quadrics",
        len(Q),
        "dimension",
        dim,
        "rank",
        D.weights.ncols(),
        "Weyl order",
        G.order(),
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    for n in range(4, 8):
        check(n)
