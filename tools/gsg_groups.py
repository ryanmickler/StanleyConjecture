"""Identify the linear groups of the 159 quadratic models, including all actions.

Run sage -python -B tools/gsg_groups.py > groups.json, optionally with
--from-jsonl as in gsg_catalogue.py. The group laws and the sparse matrix
format are described in notes/geometric_symmetries/symmetry_groups.md.
"""

import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

from sage.all import QQ, ZZ, identity_matrix, matrix, prod

import gsg_catalogue as cat
from gsg import Diagonal, echelon, incidence_graph, substitute
from gsg_levi import identify, root_spaces, series


def forms_of(record):
    """Read the quadratic relations in the split basis of a detailed record."""
    return echelon(
        {(i, j): QQ(c) for c, i, j in row["terms"]} for row in record["forms"]
    )


def sparse(row):
    """Encode a sparse rational matrix with zero-based indices."""
    return [[int(i), int(j), str(c)] for (i, j), c in sorted(row.items())]


def name(record):
    """The one-digit partition notation of the catalogue."""
    return " ".join("".join(map(str, p)) for p in record["triple"])


def presentation(r):
    """Canonical graph labels and, for repeated weights, quadratic projections."""
    forms = forms_of(r)
    n = r["coordinates"]
    if "gwg_order" in r:
        graph, colors = incidence_graph(n, forms)
        _, labels = graph.canonical_label(partition=colors, certificate=True)
        return [labels[i] for i in range(n)], (None, None, forms)
    W = matrix(QQ, r["torus_weights"])
    metric = (W.transpose() * W).inverse()
    spaces = defaultdict(list)
    for i, w in enumerate(W.rows()):
        spaces[tuple(w)].append(i)
    M = matrix(QQ, list(spaces))
    blocks = list(spaces.values())
    graph, colors, proj = cat.weight_incidence(r, W, metric, M, blocks, forms)
    _, labels = graph.canonical_label(
        partition=colors, certificate=True, edge_labels=True
    )
    return [labels[i + 1] for i in range(len(blocks))], (blocks, proj, forms)


def conjugacy(source, target):
    """Substitute x = A y to carry the source ideal to the target."""
    labels, (blocks, proj, forms) = source
    tags, (_, _, out) = target
    perm = [tags.index(x) for x in labels]
    n = len(perm)
    if blocks is None:
        coeffs = Diagonal(n, out).lift(perm, source=forms, construct=True)
        assert coeffs
        A = matrix(QQ, n, n, {(i, k): coeffs[i] for i, k in enumerate(perm)})
    else:
        A = cat.lift_blocks(lambda k: perm[k - 1] + 1, blocks, proj, forms, target[1])
    assert A.is_invertible() and echelon(substitute(forms.values(), A)) == out
    return A


def finite_generators(C):
    """Choose involutions and give defining relations of the chamber group."""
    if C.order() == 1:
        return [], []
    ids = [g for g in C if g.order() == 2]
    if C.order() == 12:
        a, b = next((a, b) for a, b in combinations(ids, 2) if (a * b).order() == 6)
        return [a, b], [(0, 0), (1, 1), (0, 1) * 6]
    assert C.order() == len(ids) + 1
    gens = []
    for g in ids:
        if not gens or g not in C.subgroup(gens):
            gens.append(g)
    assert C.order() == 2 ** len(gens)
    idx = range(len(gens))
    return gens, [(i, i) for i in idx] + [(i, j) * 2 for i, j in combinations(idx, 2)]


def lift(r, gens):
    """Lift chamber permutations to rational normalizer matrices."""
    if not gens:
        return []
    n = r["coordinates"]
    forms = forms_of(r)
    if "gwg_order" not in r:
        _, data = presentation(r)
        return [cat.lift_blocks(g, *data) for g in gens]
    D = Diagonal(n, forms)
    matrices = []
    for g in gens:
        perm = [int(g(i + 1)) - 1 for i in range(n)]
        c = D.lift(perm, construct=True)
        A = matrix(QQ, n, n, {(i, j): c[i] for i, j in enumerate(perm)})
        assert A.is_invertible() and echelon(substitute(forms.values(), A)) == forms
        matrices.append(A)
    return matrices


def relations(W, lifts, words):
    """Equations on torus multipliers so the lifts obey the defining relations."""
    n, r = W.dimensions()
    system = {}
    for word in words:
        A = identity_matrix(QQ, n)
        E = matrix(ZZ, n, len(lifts) * r)
        for j in word:
            for i, v in enumerate(A.rows()):
                ws = {tuple(W[k]) for k in v.dict()}
                assert len(ws) == 1
                for k, c in enumerate(ws.pop()):
                    E[i, r * j + k] += c
            A = A * lifts[j]
        assert A.is_diagonal()
        for i, e in enumerate(E.rows()):
            b = 1 / A[i, i]
            assert system.setdefault(tuple(e), b) == b
    return matrix(ZZ, list(system)), list(system.values())


def split(W, lifts, words):
    """Solve the multiplicative equations over the complex numbers."""
    if not lifts:
        return []
    E, b = relations(W, lifts, words)
    D, U, V = E.smith_form()

    def power(row):
        return prod((b[i] ** c for i, c in row.dict().items()), QQ.one())

    rank = E.rank()
    assert all(power(u) == 1 for u in U.rows()[rank:])
    vals = [(int(D[i, i]), power(U[i])) for i in range(rank)]
    # The Smith equations here need only rational square roots.
    y = []
    for d, b0 in vals:
        if b0 == 1 or d == 1:
            y.append(b0)
        else:
            assert d == 2 and b0.is_square()
            y.append(QQ(b0.sqrt()))
    generators = []
    for j, A in enumerate(lifts):
        E0 = W * V[j * W.ncols() : (j + 1) * W.ncols(), :rank]
        B = matrix(QQ, A)
        for i, e in enumerate(E0.rows()):
            B.rescale_row(i, prod((v**k for v, k in zip(y, e)), QQ.one()))
        generators.append(B)
    for word in words:
        assert prod(
            (generators[j] for j in word), identity_matrix(QQ, W.nrows())
        ) == identity_matrix(QQ, W.nrows())
    return generators


def describe(record):
    """Determine U, the connected Levi L, and a section of the component group."""
    W, zero_rank, red, roots = cat.trace_data(record)
    assert zero_rank == W.ncols() and red == zero_rank + len(roots)
    _, simple, metric, size = cat.root_system(W, roots)
    M, G, H = cat.groups(record, W, simple, metric, size)
    L, kernel = identify(W, simple, metric, roots, sorted(map(len, H.orbits())))
    levi, U = root_spaces(record, W, roots)
    assert len(U) + red == record["gsg_dim"]
    finite = []
    if G.order() != H.order():
        C = cat.chamber_group(M, G, H, simple, metric)[0]
        gens, words = finite_generators(C)
        finite = split(W, lift(record, gens), words)
    components = {1: "1", 2: "C2", 8: "C2^3", 12: "Dih(6)"}[int(G.order() // H.order())]
    forms = forms_of(record)
    for A in finite:
        assert echelon(substitute(forms.values(), A)) == forms
    return dict(
        representative=name(record),
        levi=L,
        components=components,
        central_kernel=kernel,
        lower_central=series(U),
        torus_weights=record["torus_weights"],
        simple_roots=[list(map(int, a)) for a in simple],
        root_generators=[
            [sparse(levi[a]), sparse(levi[tuple(-v for v in a)])] for a in simple
        ],
        unipotent_basis=[sparse(v) for v in U],
        component_generators=[sparse(A.dict()) for A in finite],
        quadrics=[sparse(row) for row in forms.values()],
    )


def classify(records):
    """Identify each model by a verified change to representative coordinates."""
    targets = {}
    models = {}
    triples = {}
    for record in records:
        n, q = record["coordinates"], record["quadrics"]
        key = f"{n}/{q}"
        source = presentation(record)
        if key not in targets:
            models[key] = describe(record)
            targets[key] = source
            A = identity_matrix(QQ, n)
        else:
            A = conjugacy(source, targets[key])
        t = cat.as_tuple(record)
        triples[name(record)] = dict(
            model=key,
            evidence=cat.evidence(t, record["lr"]),
            to_representative=sparse(A.dict()),
        )
    assert len(models) == 18 and len(triples) == 159
    return dict(models=models, triples=triples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--from-jsonl",
        type=Path,
        nargs="+",
        help="Replay the detailed survey inputs as in gsg_catalogue.py",
    )
    args = parser.parse_args()
    result = classify(cat.records(args.from_jsonl))
    json.dump(result, sys.stdout, ensure_ascii=False, separators=(",", ":"))
    print()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    main()
