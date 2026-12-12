"""Check every exported Weyl group and reflection against the catalogue.

Run sage -python -B checks/gsg_actions.py actions.jsonl after exporting
the actions with tools/gsg_catalogue.py --actions actions.jsonl.
"""

from pathlib import Path
import csv
import json
import sys
from sage.all import PermutationGroup, matrix, QQ, vector


def check(row, item):
    """Reconstruct the permutation subgroups and verify the trace reflections."""
    assert ["".join(map(str, s)) for s in item["triple"]] == [
        row[k] for k in ("mu", "nu", "lambda")
    ]
    M = matrix(QQ, item["weights"])
    idx = item["coordinate_to_weight"]
    X = M.matrix_from_rows(idx)
    R = matrix(QQ, item["plane_weights"])
    assert X * X.solve_right(R) == R
    metric = (X.transpose() * X).inverse()
    assert len(item["reflections"]) == len(item["simple_roots"])
    for perm, r in zip(item["reflections"], item["simple_roots"]):
        a = vector(QQ, r)
        h = metric * a
        assert all(
            M[perm[i]] == v - 2 * (v * h) / (a * h) * a for i, v in enumerate(M.rows())
        )

    def group(key):
        return PermutationGroup([[v + 1 for v in p] for p in item[key]])

    G, H = group("generators"), group("reflections")
    assert H.is_subgroup(G) and H.order() == int(row["connected_weyl_order"])
    assert G.order() == int(row["gwg_order"]) and sorted(map(len, G.orbits())) == list(
        map(int, row["orbits"].split())
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    with Path(__file__).with_name("geometric_symmetry_catalogue.csv").open() as f:
        rows = list(csv.DictReader(f))
    with Path(sys.argv[1]).open() as f:
        actions = list(map(json.loads, f))
    assert len(rows) == len(actions) == 159
    for row, item in zip(rows, actions):
        check(row, item)
    print("Verified all 159 permutation groups, reflections, plane weights and orbits")
