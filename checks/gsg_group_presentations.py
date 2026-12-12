"""Recheck the exported matrix presentations over QQ.

Run sage -python -B checks/gsg_group_presentations.py groups.json.
Pass --from-jsonl with a complete set of detailed records to replay a scan.
"""

import argparse
import csv
import json
from pathlib import Path
import sys

from sage.all import QQ, ZZ, identity_matrix, matrix, vector

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from gsg import Diagonal, echelon, lie, substitute
from gsg_catalogue import records
from gsg_groups import forms_of, name
from gsg_levi import bracket, series


def read(row):
    return {(i, j): QQ(c) for i, j, c in row}


def verify_section(model, W, forms):
    """Enumerate the lifted group and prove that it meets the identity component trivially."""
    n = W.nrows()
    expected = {"1": 1, "C2": 2, "C2^3": 8, "Dih(6)": 12}[model["components"]]
    simple = {tuple(a) for a in model["simple_roots"]}
    lifts = [matrix(QQ, n, n, read(row)) for row in model["component_generators"]]
    identity = identity_matrix(QQ, n)
    group = [identity]
    for g in lifts:
        assert g * g == identity and echelon(substitute(forms.values(), g)) == forms
    for a in group:
        for b in lifts:
            g = a * b
            if g not in group:
                group.append(g)
                assert len(group) <= expected
    assert len(group) == expected
    images = set()
    for A in group:
        # A normalizes the torus. Its action on weights preserves the
        # simple roots, so only the trivial action could lie in W°.
        rows = []
        for row in A.rows():
            (w,) = {tuple(W[j]) for j in row.dict()}
            rows.append(w)
        B = W.solve_right(matrix(QQ, rows))
        assert {tuple(vector(QQ, a) * B) for a in simple} == simple
        images.add(tuple(rows))
    assert len(images) == expected


def verify_lie(model, W, forms, row):
    """Generate all root spaces by brackets and compare with a new Lie calculation."""
    n = W.nrows()
    D = Diagonal(n, forms)
    assert W == D.weights and not D.torsion
    U = [read(v) for v in model["unipotent_basis"]]
    assert len(U) == int(row["unipotent_dim"]) and series(U) == model["lower_central"]
    seeds = []
    for pair, alpha in zip(
        model["root_generators"], model["simple_roots"], strict=True
    ):
        for sign, raw in zip([1, -1], pair, strict=True):
            X = read(raw)
            assert {tuple(W[i] - W[j]) for i, j in X} == {
                tuple(sign * x for x in alpha)
            }
            seeds.append(X)
    torus = [{(i, i): v for i, v in col.dict().items()} for col in W.columns()]
    roots = echelon(torus + seeds)
    while True:
        new = echelon(
            list(roots.values())
            + [bracket(a, b) for a in seeds for b in roots.values()]
        )
        if len(new) == len(roots):
            break
        roots = new
    actual = lie(n, forms)
    assert len(roots) + len(U) == len(actual) == int(row["gsg_dim"])
    assert echelon(list(roots.values()) + U) == echelon(a.dict() for a in actual)
    for u in U:
        assert all(sum(c * a[j, i] for (i, j), c in u.items()) == 0 for a in actual)


def verify(data, inputs):
    """Verify every change of coordinates in the original catalogue order."""
    with Path(__file__).with_name("geometric_symmetry_catalogue.csv").open() as f:
        catalogue = list(csv.DictReader(f))
    checked = set()
    seen = set()
    for row, r in zip(catalogue, inputs, strict=True):
        key = row["coordinates"] + "/" + row["quadrics"]
        t = name(r)
        assert t == " ".join(row[k] for k in ["mu", "nu", "lambda"])
        item = data["triples"][t]
        assert item["model"] == key and item["evidence"] == row["evidence"]
        model = data["models"][key]
        assert model["components"] == row["components"]
        assert model["levi"] == row["levi"]
        assert model["lower_central"] == list(map(int, row["lower_central"].split()))
        n = int(row["coordinates"])
        Q = echelon(read(f) for f in model["quadrics"])
        A = matrix(QQ, n, n, read(item["to_representative"]))
        assert A.is_invertible()
        assert echelon(substitute(forms_of(r).values(), A)) == Q
        if key not in checked:
            assert model["representative"] == t
            W = matrix(QQ, model["torus_weights"])
            assert W.ncols() == int(row["rank"])
            assert all(x in ZZ for x in W.list())
            verify_section(model, W, Q)
            verify_lie(model, W, Q, row)
            checked.add(key)
            print(
                key,
                model["levi"],
                model["components"],
                model["lower_central"],
                flush=True,
            )
        seen.add(t)
    assert checked == set(data["models"]) and len(checked) == 18
    assert seen == set(data["triples"]) and len(seen) == 159
    print("Verified 159 changes of coordinates and 18 matrix presentations")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", type=Path)
    parser.add_argument("--from-jsonl", type=Path, nargs="+")
    args = parser.parse_args()
    verify(json.loads(args.groups.read_text()), records(args.from_jsonl))
