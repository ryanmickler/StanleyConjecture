"""Catalogue the stabilizers and Weyl groups of the quadratic union models.

Run sage -python -B tools/gsg_catalogue.py from the repository root.
See notes/geometric_symmetries/quadratic_models.md for scope and justification.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import csv
import json
from pathlib import Path
import sys

from sage.all import Graph, PermutationGroup, QQ, matrix, vector, factorial

from gsg import echelon, Diagonal, substitute
from gsg_levi import identify, root_spaces, series, group_name
from gsg_search import candidates, coefficient, compute


def selected():
    """Take one input order and transpose, excluding empty skew lines."""
    for t in candidates(6, 15, 2):
        if sum(t[2]) <= 12 or coefficient(t) > 2:
            yield t


def pair(a, b):
    """Trace of the product of two sparse matrices."""
    return sum(c * b.get((j, i), 0) for (i, j), c in a.items())


def trace_data(record):
    """Recover the trace form on each pair of opposite Lie weights."""
    weights = matrix(QQ, record["torus_weights"])
    spaces = defaultdict(list)
    for a in record["lie_basis"]:
        chars = {tuple(weights[i] - weights[j]) for i, j, c in a}
        assert len(chars) == 1
        spaces[chars.pop()].append({(i, j): QQ(c) for i, j, c in a})
    zero = (0,) * weights.ncols()
    dims = {}
    for char, space in spaces.items():
        opp = spaces.get(tuple(-x for x in char), [])
        dims[char] = int(
            matrix(QQ, len(space), len(opp), lambda i, j: pair(space[i], opp[j])).rank()
        )
    return (
        weights,
        dims[zero],
        sum(dims.values()),
        {a for a, d in dims.items() if d and a != zero},
    )


def root_system(W, roots):
    """Simple roots, exact trace metric, and connected Dynkin components."""
    rank = W.ncols()
    zero = (0,) * rank
    pos = {a for a in roots if a > zero}
    assert len(roots) == 2 * len(pos)
    sums = {tuple(x + y for x, y in zip(a, b)) for a in pos for b in pos}
    simple = sorted(pos - sums)
    metric = (W.transpose() * W).inverse()
    graph = Graph()
    graph.add_vertices(simple)
    for a, b in combinations(simple, 2):
        e, f = vector(QQ, a), vector(QQ, b)
        dot = e * metric * f
        if dot:
            assert 2 * dot == -e * metric * e == -f * metric * f
            graph.add_edge(a, b)
    factors = []
    size = 1
    count = 0
    for block in graph.connected_components(sort=False):
        r = len(block)
        assert graph.subgraph(block).is_tree()
        if max(graph.degree(a) for a in block) <= 2:
            factors.append(f"A{r}")
            size *= factorial(r + 1)
            count += r * (r + 1)
        else:
            # D_r has two leaves directly adjacent to the fork.
            (fork,) = [v for v in block if graph.degree(v) == 3]
            assert sum(graph.degree(v) == 1 for v in graph.neighbors(fork)) >= 2
            factors.append(f"D{r}")
            size *= 2 ** (r - 1) * factorial(r)
            count += 2 * r * (r - 1)
    assert count == len(roots)
    assert matrix(QQ, len(simple), rank, simple).rank() == len(simple)
    return "+".join(sorted(factors)) or "none", simple, metric, int(size)


def connected_group(rows, simple, metric, size):
    """Represent the connected Weyl group on distinct characters by reflections."""
    index = {tuple(v): i + 1 for i, v in enumerate(rows)}
    gens = []
    for root in simple:
        a = vector(QQ, root)
        h = metric * a
        h *= 2 / (a * h)
        gens.append([index[tuple(v - (v * h) * a)] for v in rows])
    H = PermutationGroup(gens, domain=list(index.values()), canonicalize=False)
    assert H.order() == size
    return H


def weight_incidence(record, W, metric, M, blocks, forms):
    """Bound the normalizer using the weight metric and projections of quadrics."""
    gram = M * metric * M.transpose()
    counts = Counter(tuple(W[b[0][0]] - W[b[0][1]]) for b in record["lie_basis"])
    graph = Graph()
    colors = defaultdict(list)
    projections = {}
    for i, block in enumerate(blocks):
        graph.add_vertex(i + 1)
        colors[len(block), gram[i, i]].append(i + 1)
    for i, j in combinations(range(len(blocks)), 2):
        delta = tuple(M[i] - M[j])
        multiplicities = tuple(
            sorted((counts[delta], counts[tuple(-x for x in delta)]))
        )
        left, right = blocks[i], blocks[j]
        basis = (
            matrix(
                QQ,
                [
                    [f.get(tuple(sorted((k, ell))), 0) for k in left for ell in right]
                    for f in forms.values()
                ],
            )
            .row_space()
            .basis_matrix()
        )
        graph.add_edge(i + 1, j + 1, (basis.nrows(), gram[i, j], multiplicities))
        if len(left) > 1:
            projections[i, j] = basis
        if len(right) > 1:
            projections[j, i] = basis.matrix_from_columns(
                [
                    k * len(right) + ell
                    for ell in range(len(right))
                    for k in range(len(left))
                ]
            )
    return graph, [colors[k] for k in sorted(colors)], projections


def weight_graph(record, W, metric, M, blocks, forms):
    """Get the induced graph group and the pair projections in the same order."""
    graph, colors, projections = weight_incidence(record, W, metric, M, blocks, forms)
    group = graph.automorphism_group(partition=colors, edge_labels=True)
    domain = list(range(1, len(blocks) + 1))
    return PermutationGroup(
        [[g(k) for k in domain] for g in group.gens()], domain=domain
    ), projections


def lift_blocks(g, blocks, projections, forms, target_data=None):
    """Force each nonscalar block projectively using already determined blocks."""
    out_blocks, out_proj, out_forms = target_data or (blocks, projections, forms)
    perm = [int(g(i + 1)) - 1 for i in range(len(blocks))]
    assert all(len(b) == len(out_blocks[perm[i]]) for i, b in enumerate(blocks))
    known = {i: matrix(QQ, [[1]]) for i, b in enumerate(blocks) if len(b) == 1}
    while len(known) < len(blocks):
        before = len(known)
        for i, block in enumerate(blocks):
            if i in known:
                continue
            n = len(block)
            eq = []
            for j, U in known.items():
                m = U.nrows()
                source = projections[i, j]
                target = out_proj[perm[i], perm[j]]
                assert source.nrows() == target.nrows()
                for row in source.rows():
                    # A projected matrix B becomes X^t B U. Pair it with
                    # every matrix orthogonal to the target subspace.
                    partial = matrix(QQ, n, m, row) * U
                    for v in target.right_kernel().basis():
                        eq.append((partial * matrix(QQ, n, m, v).transpose()).list())
            ker = matrix(QQ, len(eq), n * n, eq).right_kernel().basis_matrix()
            if not ker.nrows():
                raise ValueError("No block satisfies the projection constraints")
            if ker.nrows() == 1:
                X = matrix(QQ, n, n, ker[0])
                if not X.is_invertible():
                    raise ValueError("Forced block is singular")
                known[i] = X

        if len(known) == before:
            raise ValueError("Underdetermined blocks")
    d = sum(map(len, blocks))
    A = matrix(QQ, d, d)
    for i, U in known.items():
        for a, k in enumerate(blocks[i]):
            for b, ell in enumerate(out_blocks[perm[i]]):
                A[k, ell] = U[a, b]
    assert A.is_invertible()
    image = echelon(substitute(forms.values(), A))
    coeffs = Diagonal(d, out_forms).lift(list(range(d)), source=image, construct=True)
    if coeffs is False:
        raise ValueError("No compatible scalar lift")
    for i, c in enumerate(coeffs):
        A.rescale_col(i, c)
    assert echelon(substitute(forms.values(), A)) == out_forms
    return A


def block_group(record, W, metric, M, blocks, H):
    """Resolve the five repeated-weight cases of the survey."""
    forms = echelon({(i, j): QQ(c) for c, i, j in q["terms"]} for q in record["forms"])
    P, proj = weight_graph(record, W, metric, M, blocks, forms)
    assert H.is_subgroup(P) and P.order() == 2 * H.order()
    assert lift_blocks(P.one(), blocks, proj, forms).is_diagonal()
    g = next(g for g in P.gens() if g not in H)
    assert lift_blocks(g, blocks, proj, forms).is_invertible()
    return P


def groups(record, W, simple, metric, size):
    """Return distinct characters and their full and connected Weyl actions."""
    groups = defaultdict(list)
    for i, v in enumerate(W.rows()):
        groups[tuple(v)].append(i)
    M = matrix(QQ, list(groups))
    H = connected_group(M.rows(), simple, metric, size)
    if M.nrows() < W.nrows():
        G = block_group(record, W, metric, M, list(groups.values()), H)
    else:
        G = PermutationGroup(
            [[i + 1 for i in g["perm"]] for g in record["normalizer_lifts"]],
            domain=list(range(1, W.nrows() + 1)),
        )
        assert G.order() == record["gwg_order"]
    assert not record["diagonal_torsion"]
    assert H.is_subgroup(G) and H.is_normal(G)
    return M, G, H


def chamber_group(M, G, H, simple, metric):
    """Find a complement of the connected Weyl group fixing a positive chamber."""
    generators = []
    diagrams = []
    for g in G.gens():
        h = g
        action = M.solve_right(
            M.matrix_from_rows([int(g(i + 1)) - 1 for i in range(M.nrows())])
        )
        # Precompose with a simple reflection at a descent until all
        # simple roots go to positive roots. Each step shortens the word.
        for _ in range(1 + len(simple) ** 2):
            images = [tuple(vector(a) * action) for a in simple]
            if set(images) == set(simple):
                break
            i = next(i for i, b in enumerate(images) if b < (0,) * len(b))
            h = H.gen(i) * h
            a = vector(QQ, simple[i])
            c = metric * a
            action -= c.column() * (a * action).row() * (2 / (a * c))
        else:
            raise ValueError("No chamber representative")
        assert M * action == M.matrix_from_rows(
            [int(h(i + 1)) - 1 for i in range(M.nrows())]
        )
        generators.append(h)
        diagrams.append([simple.index(b) + 1 for b in images])
    C = PermutationGroup(generators, domain=G.domain())
    D = PermutationGroup(diagrams)
    assert C.order() * H.order() == G.order()
    assert C.intersection(H).order() == 1
    return C, D, diagrams


def chamber(M, G, H, simple, metric):
    """Measure the chamber action on roots and on connected Dynkin components."""
    if H.order() == G.order():
        return "1", 1, 1, ""
    C, D, diagrams = chamber_group(M, G, H, simple, metric)
    graph = Graph()
    graph.add_vertices(range(len(simple)))
    for i, j in combinations(range(len(simple)), 2):
        if vector(simple[i]) * metric * vector(simple[j]):
            graph.add_edge(i, j)
    parts = list(map(frozenset, graph.connected_components(sort=False)))
    swaps = PermutationGroup(
        [
            [1 + parts.index(frozenset(p[i] - 1 for i in part)) for part in parts]
            for p in diagrams
        ]
    )
    moved = sorted(
        {
            len(part)
            for j, part in enumerate(parts)
            if any(g(j + 1) != j + 1 for g in swaps.gens())
        }
    )
    if len(simple) == 6 and C.order() == 12:
        assert any(len(g.cycle_tuples()) == 1 and g.order() == 6 for g in D)
    if len(simple) in (4, 5) and all(len(part) == 1 for part in parts):
        assert max(len(g.cycle_tuples()) for g in D) == len(simple) - 3
    if C.order() == 12:
        from sage.all import DihedralGroup

        assert C.is_isomorphic(DihedralGroup(6))
        description = "Dih(6)"
    else:
        assert all(g.order() <= 2 for g in C)
        description = {2: "C2", 8: "C2^3"}[int(C.order())]
    return description, int(D.order()), int(swaps.order()), " ".join(map(str, moved))


def profile(record, actions=None):
    """Calculate the invariants of the identity component and the full normalizer."""
    W, central, red, roots = trace_data(record)
    assert central == W.ncols() and red == central + len(roots)
    types, simple, metric, size = root_system(W, roots)
    M, G, H = groups(record, W, simple, metric, size)
    comp, di, sw, moved = chamber(M, G, H, simple, metric)
    L, _ = identify(W, simple, metric, roots, sorted(map(len, H.orbits())))
    _, U = root_spaces(record, W, roots)
    assert red + len(U) == record["gsg_dim"]
    lower = series(U)
    if actions is not None:
        # All permutations use zero-based indices on distinct weights.
        def images(g):
            return [int(g(i + 1)) - 1 for i in range(M.nrows())]

        ids = {tuple(v): i for i, v in enumerate(M.rows())}
        item = dict(
            triple=record["triple"],
            weights=[list(map(int, v)) for v in M.rows()],
            coordinate_to_weight=[ids[tuple(v)] for v in W.rows()],
            plane_weights=record["plane_weights"],
            simple_roots=[list(map(int, a)) for a in simple],
            reflections=[images(h) for h in H.gens()],
            generators=[images(g) for g in G.gens()],
        )
        print(json.dumps(item, separators=(",", ":")), file=actions)
    return dict(
        rank=int(W.ncols()),
        root_type=types,
        center_rank=int(W.ncols() - len(simple)),
        unipotent_dim=int(record["gsg_dim"] - red),
        components=comp,
        connected_weyl_order=size,
        gwg_order=int(G.order()),
        distinct_weights=int(M.nrows()),
        orbits=" ".join(map(str, sorted(map(len, G.orbits())))),
        diagram_order=di,
        factor_order=sw,
        moved_ranks=moved,
        levi=L,
        lower_central=" ".join(map(str, lower)),
        stabilizer=group_name(
            L, lower, comp, record["coordinates"], record["quadrics"]
        ),
    )


def strip_columns(triple):
    """Count occupied columns when one input is a hook and the other cuts out a vertical strip."""
    a, b, c = triple
    columns = set()
    for mu, nu in ((a, b), (b, a)):
        if nu != (2,) + (1,) * (sum(nu) - 2):
            continue
        rows = mu + (0,) * (len(c) - len(mu))
        if all(x - y in (0, 1) for x, y in zip(c, rows)):
            columns.add(len({x for x, y in zip(c, rows) if x != y}))
    if not columns:
        return None
    (n,) = columns
    return n


def evidence(triple, lr):
    """Associate a row with the separate cone checks, by triple."""
    a, b, c = triple
    if triple == ((3, 1, 1), (4, 3, 2, 1), (5, 4, 3, 2, 1)):
        return "model too large"
    if lr == 2:
        return "full quadratic"
    if strip_columns(triple) in (4, 5):
        return "full via strip"
    if (a, c) == ((3, 2, 2), (5, 4, 3, 2, 1)) and b in (
        (4, 2, 2),
        (3, 3, 2),
        (3, 3, 1, 1),
    ):
        return "full with cubics"
    if a == b == (3, 2, 1) and c in ((4, 3, 2, 2, 1), (5, 3, 2, 1, 1)):
        return "model and radical"
    return "model"


def as_tuple(record):
    """Read a hashable partition triple from a detailed record."""
    return tuple(tuple(p) for p in record["triple"])


def records(files):
    """Use the same input set whether computing afresh or replaying detailed JSONL."""
    if not files:
        for triple in selected():
            yield compute(triple, details=True)
        return
    cache = {}
    for path in files:
        with path.open() as rows:
            for line in rows:
                record = json.loads(line)
                t = as_tuple(record)
                if t in cache:
                    raise ValueError(f"duplicate {t}")
                cache[t] = record
    triples = list(selected())
    if set(cache) != set(triples):
        raise ValueError("Expected one detailed record per selected triple")
    for t in triples:
        yield cache[t]


def row(record, actions=None):
    """Attach the triple, equation counts and evidence to the computed profile."""
    t = as_tuple(record)
    assert record["lr"] == coefficient(t)
    mu, nu, lam = ("".join(map(str, p)) for p in t)
    assert max(t[2]) < 10
    n = record["coordinates"]
    assert record["tangent_dim"] == n + record["vertex_dim"] == 2 * sum(t[2]) + n // 2
    return dict(
        size=sum(t[2]),
        mu=mu,
        nu=nu,
        **{"lambda": lam},
        lr=record["lr"],
        evidence=evidence(t, record["lr"]),
        vertex=record["vertex_dim"],
        coordinates=n,
        quadrics=record["quadrics"],
        gsg_dim=record["gsg_dim"],
        **profile(record, actions),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--from-jsonl",
        type=Path,
        nargs="+",
        help="Replay saved compute(..., details=True) records for the full selection",
    )
    parser.add_argument(
        "--actions",
        type=Path,
        help="Also export the permutation actions and torus weights as JSONL",
    )
    args = parser.parse_args()
    if args.actions is None:
        write_csv(args.from_jsonl, None)
    else:
        with args.actions.open("w") as actions:
            write_csv(args.from_jsonl, actions)


def write_csv(files, actions):
    """Write one row per selected triple in the order used by candidates."""
    writer = None
    for record in records(files):
        data = row(record, actions)
        if writer is None:
            writer = csv.DictWriter(
                sys.stdout, fieldnames=list(data), lineterminator="\n"
            )
            writer.writeheader()
        writer.writerow(data)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Sage with assertions enabled")
    main()
