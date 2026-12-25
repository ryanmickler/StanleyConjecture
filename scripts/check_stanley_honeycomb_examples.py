"""Reproduce the five examples in notes/stanley_8_5/canonical_diagram/examples.md.

Run python3 -B scripts/check_stanley_honeycomb_examples.py from the repository.
The examples use the binary boundary rule, with no root density shortcut.
--write refreshes the data block of the standalone HTML reader.
--sage checks both symbolic pairings and a separate Gram-Schmidt calculation.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import accumulate, combinations_with_replacement, product
import json
from pathlib import Path

from stanley_honeycomb_hooks import _from_hive, _intersection, _span
from stanley_honeycomb_pair import _eligible, _kernel, diagram, effective_states, pair, relations
from stanley_tableau_hooks import _dot, _primitive, _shapes, _triangle, _width


# Strings are one-box leaves, pairs are horizontal sums, singletons transpose.
A, B = "left", "right"
ROW = (A, B)
COLUMN = (ROW,)
P, Q = ((A, A),), ((B, B),)
S = (P, Q)
RECTANGLE = (S, COLUMN)
TALL = (RECTANGLE,)
EXTENDED = (S, ((A, (B, B)),))

# Expected product letters in the highlighted class in shape and row order.
CASES = [
    ("One row", ROW, [[0, 1]], (0, 0), "LLU"),
    ("One column", COLUMN, [[0], [1]], (0, 0), "LUU"),
    ("Two equal rows", RECTANGLE, [[0, 0, 1], [0, 1, 2]], (1, 1), "LLU"),
    ("Three equal rows", TALL, [[0, 0], [0, 1], [1, 2]], (1, 1), "LUU"),
    ("A dependent first box", EXTENDED, [[0, 0, 1], [0, 1, 2], [2]], (1, 1), "ULU"),
]

READER = (Path(__file__).resolve().parents[1] / "notes" / "stanley_8_5" / "canonical_diagram"
          / "explorer.html")


@cache
def shapes(tree):
    if tree == A:
        return ((1,), (), (1,))
    if tree == B:
        return ((), (1,), (1,))
    if len(tree) == 1:
        return tuple(tuple(sum(d > j for d in shape) for j in range(_width(shape, 0)))
                     for shape in shapes(tree[0]))
    return tuple(tuple(_width(x, i) + _width(y, i) for i in range(max(len(x), len(y))))
                 for x, y in zip(shapes(tree[0]), shapes(tree[1])))


def check_unique(rows, boundary):
    """For these small shapes, enumerate the fillings of the stated content."""
    mu, nu, lam = boundary
    options = [list(combinations_with_replacement(range(1, len(nu) + 1), d - _width(mu, i)))
               for i, d in enumerate(lam)]
    solutions = []
    for parts in product(*options):
        filling = [[0] * _width(mu, i) + list(part) for i, part in enumerate(parts)]
        if any(c and filling[i - 1][j] >= c for i in range(1, len(lam))
               for j, c in enumerate(filling[i])):
            continue
        counts = Counter()
        for c in (v for row in filling for v in reversed(row) if v):
            counts[c] += 1
            if c > 1 and counts[c] > counts[c - 1]:
                break
        else:
            if tuple(counts[i] for i in range(1, len(nu) + 1)) == nu:
                solutions.append(filling)
    assert solutions == [rows], solutions


def hive(triangle):
    grid = [[0]]
    for row in triangle:
        last = grid[-1]
        grid.append([x + y for x, y in zip(last + [last[-1]], accumulate(row))])
    assert _from_hive(grid) == triangle
    return grid


def check_rectangle_hive(grid):
    """Check the three summand hives and the four dual vertices in Example 3."""
    parts = ([[0], [1, 1], [2, 2, 2]], [[0], [0, 1], [0, 1, 2]],
             [[0], [1, 1], [1, 2, 2]])
    for part, tree in zip(parts, (P, Q, COLUMN)):
        assert _shapes(_from_hive(part)) == shapes(tree)
    assert grid == [[sum(entries) for entries in zip(*row)] for row in zip(*parts)]
    (a,), (b, c), (d, e, f) = grid
    vertices = [(b - a, c - b, a - c), (e - c, c - b, b - e),
                (d - b, e - d, b - e), (e - c, f - e, c - f)]
    assert vertices == [(2, 1, -3), (2, 1, -3), (1, 2, -3), (2, 1, -3)]


@cache
def space(tree, n, a, leg):
    """Literal binary recursion in a common square, using sparse integer bases."""
    boundary = shapes(tree)
    kept = _eligible(boundary, n, a, leg)
    if isinstance(tree, str):
        forms = [{(0 if tree == A else 1, 0): 1, (2, 0): 1}] if a == leg == 0 else []
        return tuple(_kernel(kept, forms))
    if len(tree) == 2:
        return _span(v for k in range(a + 1)
                     for v in _intersection(space(tree[0], n, k, leg),
                                            space(tree[1], n, a - k, leg)))
    forms = []
    for v in space(tree[0], n, leg, a):
        equation = {}
        for s, i in kept:
            # Test both inequalities on the actual signed incidence entry.
            total = sum(c for (t, j), c in v.items() if s == t and
                        j + a < _width(boundary[s], i) and j < _width(boundary[s], i + leg))
            if total:
                equation[s, i] = -total if s == 2 else total
        forms.append(equation)
    return tuple(_kernel(kept, forms))


def reduced_forms(indices, basis):
    """Reduce the equations for H so their columns give quotient coordinates."""
    forms = list(_kernel(indices, basis))
    lead = 0
    for index in indices:
        k = next((j for j in range(lead, len(forms)) if forms[j].get(index)), None)
        if k is None:
            continue
        forms[lead], forms[k] = forms[k], forms[lead]
        pivot = forms[lead]
        for j, v in enumerate(forms):
            if j != lead and v.get(index):
                row = {i: pivot[index] * v.get(i, 0) - v[index] * pivot.get(i, 0)
                       for i in pivot.keys() | v.keys()}
                forms[j] = _primitive(row)
        lead += 1
    assert lead == len(forms)
    for v in forms:
        assert abs(v[min(v)]) == 1
    return [{k: c * v[min(v)] for k, c in v.items()} for v in forms]


def row_name(index):
    return "xyz"[index[0]] + str(index[1])


def check_products(boundary, classes, number, guide):
    """Compare the actual scan with both integral forms over rational functions."""
    from sage.all import PolynomialRing, QQ, SymmetricFunctions
    from check_stanley_tableau_hooks import integral_forms, pairing, q as q0, t as t0

    def vectors(J):
        powers = J.realization_of().p()
        x, y, z = (powers(J[shape]) for shape in boundary)
        return x * y, z

    K = PolynomialRing(QQ, "alpha").fraction_field()
    alpha = K.gen()
    M = PolynomialRing(QQ, "q,t").fraction_field()
    q, t = M.gens()
    jack, mac = K.one(), M.one()
    for item in classes:
        a, leg = item["pair"]
        for _, _, _, letter, _ in item["cells"]:
            i, j = (a, leg + 1) if letter == "L" else (a + 1, leg)
            jack *= i * alpha + j
            mac *= 1 - q**i * t**j

    v, w = vectors(SymmetricFunctions(K).jack(t=alpha).J())
    assert jack == v.scalar_jack(w, t=alpha), boundary
    v, w = vectors(SymmetricFunctions(M).macdonald(q=q, t=t).J())
    assert mac == v.scalar_qt(w, q=q, t=t), boundary

    # This numerical comparison constructs the forms from monomials afresh.
    x, y, z = (integral_forms(sum(shape))[shape] for shape in boundary)
    assert mac(q0, t0) == pairing(x * y, z), boundary
    assert f"| {number} | {jack(1)} | {mac(q0, t0)} |" in guide
    print("  Jack at 1", jack(1), "Macdonald at (2,3)", mac(q0, t0))


def example(name, tree, rows, focus, letters, sage=False):
    boundary = shapes(tree)
    triangle = _triangle(rows)
    assert _shapes(triangle) == boundary
    check_unique(rows, boundary)
    physical = diagram(triangle)
    height, n = len(rows), sum(boundary[2])
    by_class = {}
    for s, shape in enumerate(boundary):
        for i, d in enumerate(shape):
            for j in range(d):
                key = d - j - 1, sum(w > j for w in shape[i + 1:])
                by_class.setdefault(key, []).append((s, i, j))
    classes = []
    for (a, leg), boxes in sorted(by_class.items()):
        kept = _eligible(boundary, height, a, leg)
        H = space(tree, n, a, leg)
        small = relations(triangle, a, leg)
        extra = [{(s, i): 1} for s in range(3) for i in range(height, n)]
        expected = small + tuple(extra)
        assert len(H) == len(expected) == len(_span(H + expected))
        assert all(set(v) <= set(kept) for v in small)
        equations = reduced_forms(kept, small)
        assert all(_dot(v, w) == 0 for v in equations for w in small)
        assert len(_span(equations)) == len(kept) - len(small)
        previous, cells = (), []
        states = effective_states(triangle, a, leg)
        for s, i, j in boxes:
            vector = [v.get((s, i), 0) for v in equations]
            image = {k: value for k, value in enumerate(vector) if value}
            larger = _span(previous + (image,))
            letter = "L" if len(larger) > len(previous) else "U"
            assert letter == states[s, i, j]
            assert physical[s, i, j] == ("UL"["LU".index(letter)] if s == 2 else letter)
            previous = larger
            cells.append([s, i, j, letter, vector])
        assert len(previous) == len(equations)
        assert pair(triangle, a, leg) == (len(boxes) - len(equations), len(equations))
        if (a, leg) == focus:
            assert "".join(c[3] for c in cells) == letters
            if tree == RECTANGLE:
                # The two equations and the output reversal in the examples note.
                assert equations == [{(0, 0): 1, (2, 0): 1}, {(1, 0): 1, (2, 0): 1}]
                assert all(physical[s, i, j] == "L" for s, i, j, _, _ in cells)
        classes.append(dict(pair=[a, leg], rows=list(map(row_name, kept)), cells=cells,
                            forms=[{row_name(k): v[k] for k in sorted(v)} for v in equations]))
    # Check the physical summary and every displayed dimension table.
    guide = READER.with_name("examples.md").read_text(encoding="utf8")
    number = next(k for k, case in enumerate(CASES, 1) if case[0] == name)
    labels = ["/".join("".join(physical[s, i, j] for j in range(d))
                       for i, d in enumerate(shape)) for s, shape in enumerate(boundary)]
    summary = " | ".join(f"`{x}`" for x in labels)
    assert f"| {number} | {summary} |" in guide
    if number >= 3:
        section = guide.split(f"\n## {number}. ", 1)[1].split("\n## ", 1)[0]
        for item in classes:
            a, leg = item["pair"]
            dim = len(item["rows"])
            rank = len(item["forms"])
            word = "".join(cell[3] for cell in item["cells"])
            assert f"| $({a},{leg})$ | {dim} | {dim - rank} | {word} |" in section
    assert focus in by_class
    assert sum(len(item["forms"]) for item in classes) == n
    print(name, boundary, "classes", len(classes), "effective lower", n)
    if sage:
        check_products(boundary, classes, number, guide)
    grid = hive(triangle)
    if tree == RECTANGLE:
        check_rectangle_hive(grid)
    return dict(name=name, shapes=boundary, tableau=rows, hive=grid, focus=focus, classes=classes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--sage", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    data = [example(*case, sage=args.sage) for case in CASES]
    before, rest = READER.read_text(encoding="utf8").split('<script id="examples" type="application/json">')
    old, after = rest.split("</script>", 1)
    new = "\n" + json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n"
    if args.write:
        READER.write_text(before + '<script id="examples" type="application/json">' +
                          new + "</script>" + after, encoding="utf8")
    elif old != new:
        raise SystemExit("Reader data is stale. Run again with --write.")
    print("Checked", sum(len(x["classes"]) for x in data), "classes and",
          sum(len(c["cells"]) for x in data for c in x["classes"]), "physical labels")


if __name__ == "__main__":
    main()
