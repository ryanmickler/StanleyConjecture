"""Check the hive rule against the interpolation algorithm on unique tableaux.

Run sage -python -B scripts/check_stanley_honeycomb_hooks.py 10.
Only the test input generator uses Sage.
"""

from collections import defaultdict
from itertools import accumulate
import sys

from check_stanley_tableau_hooks import Partitions, tableaux
import stanley_tableau_hooks as reference
from stanley_honeycomb_hooks import Honeycomb, _roots, _span, hook_count
from stanley_honeycomb_pair import diagram, pair


def hive(x):
    """Pak–Vallejo, Theorem 4.1, with j as the outer index."""
    h = [[0]]
    for row in x:
        prev = h[-1]
        h.append([a + b for a, b in zip(prev + [prev[-1]], accumulate(row))])
    return h


def spaces(vectors):
    by_weight = defaultdict(list)
    for v in vectors:
        by_weight[reference._weight(next(iter(v)))].append(v)
    return by_weight


def check_new_densities(model, roots):
    """Reuse the cuts without recomputing any flags for the new densities."""
    if len(roots) < 2:
        return
    formulas = [model.intervals(leg) for leg in range(model.height)]
    for densities in (tuple(1 + i % 2 for i in range(len(roots))),
                      tuple(2 * (i % 2) for i in range(len(roots)))):
        x = tuple(tuple(sum(n * a[j][i] for n, (a, _) in zip(densities, roots) if j < len(a))
                        for i in range(j + 2)) for j in range(model.height))
        x = tuple(filter(any, x))
        weights = spaces(reference._vectors(x))
        for leg, triples in enumerate(formulas):
            for arm in range(sum(x[0]) + 1):
                upper, lower = hook_count(triples, densities, arm)
                assert lower == len(weights[arm + 1, -leg])
                assert upper == len(weights[-arm, leg + 1])


def check(x):
    model = Honeycomb.from_hive(hive(x))
    assert model.shapes == reference._shapes(x)
    old = spaces(reference._vectors(x))
    new = spaces(model._vectors())
    assert old.keys() == new.keys()
    for w in old:
        assert len(new[w]) == len(old[w]) == len(_span(old[w] + new[w])), w
    expected = defaultdict(lambda: [0, 0])
    for (k, s), space in old.items():
        if k > 0:
            expected[k - 1, -s][1] += len(space)
        else:
            expected[-k, s - 1][0] += len(space)
    assert model.counts() == {p: tuple(ns) for p, ns in expected.items()}

    # Check all pairs in the rectangle, including those absent from the shapes.
    for arm in range(sum(x[0]) if x else 1):
        for leg in range(max(1, len(x))):
            assert pair(x, arm, leg) == tuple(expected.get((arm, leg), (0, 0))), (arm, leg)

    # Reading the physical diagram back into the product flips the output.
    states = diagram(x)
    observed = defaultdict(lambda: [0, 0])
    for side, shape in enumerate(model.shapes):
        for i, d in enumerate(shape):
            for j in range(d):
                state = states[side, i, j]
                p = d - j - 1, sum(t > j for t in shape[i + 1:])
                observed[p][(state == "L") != (side == 2)] += 1
    assert observed == expected

    # Reversing the root order permutes the coordinates of the cuts.
    roots = tuple(_roots(x))
    check_new_densities(model, roots)
    reverse = Honeycomb(x, roots[::-1])
    for leg in range(len(x)):
        triples = model.intervals(leg)
        assert len(triples) == 3 * (len(x) - leg)
        assert all(a <= b <= c for triple in triples for a, b, c in zip(*triple))
        assert sorted(p for _, p, _ in triples) == sorted(
            p[::-1] for _, p, _ in reverse.intervals(leg))
        # Specialize to each primitive ray, retaining the original row padding.
        for j, rows in enumerate(model.rows):
            densities = tuple(int(i == j) for i in range(len(roots)))
            component = spaces(rows)
            for arm in range(model.boundaries[j][2][0] + 1):
                upper, lower = hook_count(triples, densities, arm)
                assert lower == len(component[arm + 1, -leg])
                assert upper == len(component[-arm, leg + 1])


if __name__ == "__main__":
    total = 0
    for n in range(int(sys.argv[1]) + 1):
        for lam in Partitions(n):
            for mu, nu, rows in tableaux(lam):
                try:
                    check(reference._triangle(rows))
                except Exception:
                    print("Input", mu, nu, lam, rows, flush=True)
                    raise
                total += 1
        print("Through size", n, "checked", total, flush=True)
