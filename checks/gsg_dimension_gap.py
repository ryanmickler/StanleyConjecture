"""Exhibit a 27-dimensional orbit on the 52-coordinate, 49-quadric model.

Run sage -python -B checks/gsg_dimension_gap.py. The model has dimension
at least 31 before removing its vertex. The union germ has dimension 30.
"""

from pathlib import Path
import sys
from sage.all import QQ, Graph, matrix, vector

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg_search import compute
from gsg_alternating_cone import grid_check


def check():
    triple = ((3, 1, 1), (4, 3, 2, 1), (5, 4, 3, 2, 1))
    assert grid_check(triple) == -73952551895040000
    record = compute(triple, details=True)
    n = record["coordinates"]
    forms = record["forms"]
    assert (n, len(forms), record["vertex_dim"], record["gwg_order"]) == (
        52,
        49,
        4,
        115200,
    )
    graph = Graph()
    graph.add_vertices(range(n))
    for f in forms:
        for _, i, j in f["terms"]:
            assert i != j
            graph.add_edge(i, j)
    left, right = map(sorted, graph.bipartite_sets())
    assert len(left) == len(right) == 26

    def jacobian(point):
        J = matrix(QQ, len(forms), n)
        for h, f in enumerate(forms):
            for c, i, j in f["terms"]:
                J[h, i] += QQ(c) * point[j]
                J[h, j] += QQ(c) * point[i]
        return J

    # The support is bipartite, so fixing the left coordinates makes all
    # equations linear in the remaining variables.
    v = vector(QQ, [i * i + 3 * i + 1 if i in left else 0 for i in range(n)])
    K = jacobian(v).matrix_from_columns(right).right_kernel().basis_matrix()
    assert K.nrows() == 1
    for j, i in enumerate(right):
        v[i] = K[0, j]
    J = jacobian(v)
    assert (J * v).is_zero()
    D = matrix(QQ, len(record["lie_basis"]), n)
    for h, M in enumerate(record["lie_basis"]):
        for i, j, c in M:
            D[h, i] += QQ(c) * v[j]
    assert (J * D.transpose()).is_zero()
    assert D.rank() == n - J.rank() == 27
    print(
        "Orbit and tangent space both have dimension 27. The model exceeds the cone dimension."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    check()
