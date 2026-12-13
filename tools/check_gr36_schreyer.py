#!/usr/bin/env python3
"""Construct and check the entire polynomial resolution of the cone over Gr(3,6).

Run python3 -B tools/check_gr36_schreyer.py. No computer algebra packages.
The integer labels 0,...,19 enumerate the increasing triples lexicographically.
A module term (i, m) means basis position i times the sorted tuple m of variables.
Each column is a sparse dictionary of terms to signed coefficients.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from functools import cache

from check_flow_tangent_cone import TRIPLES, leq, minors, combine
from check_flow_plucker_resolution import plucker, label, flow_modules, predict, cone


def add(f, key, value):
    c = f.get(key, 0) + value
    if c:
        f[key] = c
    else:
        f.pop(key, None)


@cache
def mul(a, b):
    return tuple(sorted(a+b))


@cache
def diff(a, b):
    """Monomial a / gcd(a,b), allowing repeated variables."""
    v = list(a)
    for i in b:
        if i in v:
            v.remove(i)
    return tuple(v)


def axpy(out, a, m, f):
    for (i, x), c in f.items():
        add(out, (i, mul(m, x)), a*c)


def apply(matrix, column):
    out = {}
    for (i, m), value in column.items():
        axpy(out, value, m, matrix[i])
    return out


def quadratic_columns():
    """Pull back to the generic 3 x 6 matrix and solve in standard products."""
    standard = {}
    for i, x in enumerate(TRIPLES):
        for j, y in enumerate(TRIPLES):
            if leq(x, y):
                p = minors(x, y)
                pivot = tuple(zip(x, y))
                assert min(p) == pivot and p[pivot] == 1 and pivot not in standard
                standard[pivot] = ((i, j), p)
    columns = []
    for i, j in combinations(range(20), 2):
        if leq(TRIPLES[i], TRIPLES[j]):
            continue
        f = {(0, (i, j)): 1}
        p = minors(TRIPLES[i], TRIPLES[j])
        while p:
            w = min(p)
            m, g = standard[w]
            assert m[0] < i
            add(f, (0, m), -p[w])
            p = combine((1, p), (-p[w], g))
        columns.append(f)
    assert len(columns) == 35
    return columns


def lead(column):
    """The first entry is the proposed monic initial term, checked separately."""
    return next(iter(column))


def key(basis, term):
    i, m = term
    x, history = basis[i]
    v = mul(x, m)
    return len(v), v, history


def groups(matrix):
    by_index = defaultdict(list)
    for j, f in enumerate(matrix):
        i, m = lead(f)
        by_index[i].append((j, m))
    return by_index


def next_matrix(matrix):
    """Schreyer lifts for the minimal monomial generators of the next frame."""
    out = []
    buckets = groups(matrix)
    for lst in buckets.values():
        for t, (j, m) in enumerate(lst):
            earlier = lst[:t]
            candidates = {diff(x, m) for i, x in earlier}
            for s in sorted(candidates, key=lambda v: (len(v), v)):
                if any(u != s and not diff(u, s) for u in candidates):
                    continue
                g = {(j, s): 1}
                p = apply(matrix, g)
                # Start with an earlier divisor of the leading product.
                _, y = lead(matrix[j])
                x = mul(y, s)
                i, v = next((i, v) for i, v in earlier if not diff(v, x))
                a = diff(x, v)
                add(g, (i, a), -1)
                axpy(p, -1, a, matrix[i])
                pending = []
                # Cancel divisible terms in any order. An irreducible term
                # is held aside until all its other contributions have arrived.
                while p:
                    (index, x), c = p.popitem()
                    for i, v in buckets.get(index, ()):
                        if not diff(v, x):
                            a = diff(x, v)
                            add(g, (i, a), -c)
                            add(p, (index, x), c)
                            axpy(p, -c, a, matrix[i])
                            break
                    else:
                        pending.append(((index, x), c))
                rem = {}
                for term, c in pending:
                    add(rem, term, c)
                assert not rem
                out.append(g)
    return out


def verify_step(basis, matrix, syzygies):
    """Verify the exactness certificate without using the lift algorithm."""
    new = []
    for j, f in enumerate(matrix):
        h = lead(f)
        assert f[h] == 1 and max(f, key=lambda t: key(basis, t)) == h
        _, x, prev = key(basis, h)
        new.append((x, prev+(j,)))
    for g in syzygies:
        assert not apply(matrix, g)
    nxt = groups(syzygies)
    pairs = 0
    for group in groups(matrix).values():
        for (_, x), (j, y) in combinations(group, 2):
            assert any(not diff(m, diff(x, y)) for _, m in nxt[j])
            pairs += 1
    return new, pairs


@cache
def weight(m):
    c = Counter(k for i in m for k in TRIPLES[i])
    return tuple(c[i] for i in range(6))


def check_grading(bases, differentials):
    """Homogeneity in all six labels, including the terms off the diagonal."""
    for h, matrix in enumerate(differentials):
        for j, f in enumerate(matrix):
            for i, m in f:
                assert weight(mul(bases[h][i][0], m)) == weight(bases[h+1][j][0])


def build():
    bases = [[((), ())]]
    differentials = []
    matrix = quadratic_columns()
    while matrix:
        syzygies = next_matrix(matrix)
        new, pairs = verify_step(bases[-1], matrix, syzygies)
        bases.append(new)
        differentials.append(matrix)
        print("d", len(differentials), "columns", len(matrix), "terms",
              sum(map(len, matrix)), "critical pairs", pairs, flush=True)
        matrix = syzygies
    check_grading(bases, differentials)
    return bases, differentials


def compress(bases, matrices):
    """Cancel a unit pivot by a polynomial basis change, retaining actual maps."""
    chosen = [[] for _ in matrices]
    removed = [set() for _ in bases]
    for h, matrix in enumerate(matrices):
        rows = defaultdict(set)
        for j, column in enumerate(matrix):
            if j in removed[h+1]:
                continue
            for i, m in column:
                rows[i].add(j)
        coefficients = Counter()
        # Columns already processed have no remaining constant entries.
        # A later unit pivot cannot introduce a constant into such a column.
        for j, column in enumerate(matrix):
            if j in removed[h+1]:
                continue
            candidates = [i for i, m in column if not m]
            if not candidates:
                continue
            i = min(candidates, key=lambda i: (abs(column[i, ()]) != 1, len(rows[i]), i))
            value = column[i, ()]
            inv = value if abs(value) == 1 else Fraction(1, value)
            # Unit in Z[1/6], so elimination works in every characteristic > 3.
            for a in (abs(value.numerator), value.denominator):
                while a % 2 == 0:
                    a //= 2
                while a % 3 == 0:
                    a //= 3
                assert a == 1
            coefficients[abs(value)] += 1
            chosen[h].append((i, j))
            removed[h].add(i)
            removed[h+1].add(j)
            # All rows[k] may overestimate support. Ignore stale entries.
            for l in tuple(rows[i]):
                if l in removed[h+1]:
                    continue
                f = matrix[l]
                row = [(m, c) for (t, m), c in f.items() if t == i]
                if row:
                    for m, c in row:
                        axpy(f, -c*inv, m, column)
                    assert all(t != i for t, _ in f)
                    for t, m in f:
                        rows[t].add(l)
        if coefficients:
            print("Cancel in", h+1, "pairs", sum(coefficients.values()),
                  "absolute pivots", dict(coefficients), flush=True)
        if h+1 < len(matrices):
            for f in matrices[h+1]:
                for key in [k for k in f if k[0] in removed[h+1]]:
                    del f[key]
    pos = [{j: t for t, j in enumerate(i for i in range(len(B)) if i not in drops)}
           for B, drops in zip(bases, removed)]
    minimal = [[B[i] for i in cols] for B, cols in zip(bases, pos)]
    maps = [[{(pos[h][i], m): c for (i, m), c in M[j].items()}
             for j in pos[h+1]] for h, M in enumerate(matrices)]
    check_grading(minimal, maps)
    assert all(m for M in maps for f in M for i, m in f)
    assert all(not apply(M, g) for M, N in zip(maps, maps[1:]) for g in N)
    return minimal, maps, chosen


def compare(bases, maps, flows):
    actual = Counter((i, weight(x)) for i, B in enumerate(bases) for x, _ in B)
    print("Minimal ranks", list(map(len, bases)))
    print("Nonzero differential terms", list(sum(map(len, M)) for M in maps))
    print("Internal degree shifts", [dict(Counter(len(x) for x, _ in B)) for B in bases])
    published = Counter({(i, label(w)): n for (i, w), n in plucker().items()})
    assert actual == published
    print("Schur character comparison passed in", len(actual), "homological degree and weight pairs")
    if flows:
        _, reduced = flow_modules()
        flow_character = predict(cone(reduced))
        assert actual == Counter({(i, label(w)): n for (i, w), n in flow_character.items()})
        print("All minimal characters agree with the flow computation")


def modular(bases, matrices, prime):
    """Reduce the integral resolution at the origin in positive characteristic."""
    dimensions = [Counter(len(x) for x, _ in B) for B in bases]
    for h, matrix in enumerate(matrices):
        pivots = {}
        for j, column in enumerate(matrix):
            v = {i: c % prime for (i, m), c in column.items() if not m and c % prime}
            while v:
                i = min(v)
                if i not in pivots:
                    a = pow(v[i], -1, prime)
                    pivots[i] = {k: a*c % prime for k, c in v.items()}
                    d = len(bases[h+1][j][0])
                    assert len(bases[h][i][0]) == d
                    dimensions[h][d] -= 1
                    dimensions[h+1][d] -= 1
                    break
                a = v[i]
                for k, c in pivots[i].items():
                    b = (v.get(k, 0)-a*c) % prime
                    if b:
                        v[k] = b
                    else:
                        v.pop(k, None)
    return [+row for row in dimensions]


def check_small_characteristics(bases, matrices, char_zero):
    """Check both tables of Gruson, Sam and Weyman, Remark 6.11."""
    core = [Counter(len(m) for m, _ in B) for B in char_zero]
    for p, extra in [(2, [(2, 4, 1), (7, 10, 1)]),
                     (3, [(3, 5, 20), (4, 6, 1), (5, 8, 1), (6, 9, 20)])]:
        expected = [c.copy() for c in core]
        for i, d, count in extra:
            expected[i][d] += count
            expected[i+1][d] += count
        actual = modular(bases, matrices, p)
        assert expected == actual, (p, actual)
        print("Characteristic", p, [sum(x.values()) for x in actual])


def quadratic_relations(matrix, minimal):
    """Express the 80 quadratic columns using the 140 linear generators."""
    linear = [j for j, f in enumerate(matrix) if all(len(m) == 1 for i, m in f)]
    assert [matrix[j] for j in linear] == minimal and len(linear) == 140
    pivots = {}
    for j, col in enumerate(minimal):
        for x in range(20):
            v, cert = {}, {(j, (x,)): 1}
            axpy(v, 1, (x,), col)
            while v:
                key = min(v)
                if key not in pivots:
                    pivots[key] = v, cert
                    break
                w, vec = pivots[key]
                a = Fraction(-v[key], w[key])
                axpy(v, a, (), w)
                axpy(cert, a, (), vec)
    assert len(pivots) == 20*140-189
    out = {}
    for j, col in enumerate(matrix):
        if j in linear:
            continue
        v, cert = col.copy(), {}
        while v:
            key = min(v)
            w, vec = pivots[key]
            a = Fraction(v[key], w[key])
            axpy(v, -a, (), w)
            axpy(cert, a, (), vec)
        assert apply(minimal, cert) == col
        out[j] = cert
    assert len(out) == 80
    print("Redundant quadratic columns", len(out), "certificate terms", sum(map(len, out.values())))
    return linear, out


def pivot_minors(bases, matrices, chosen, minimal):
    """Explicit nonzero minors for the one-sided bounds of Gr36Betti.lean.

    Work modulo five to witness nonzero integer determinants. In each
    internal degree the listed columns are independent on the listed rows.
    """
    indices = []
    occupied = [set() for _ in bases]
    for h, matrix in enumerate(matrices):
        by_degree = defaultdict(list)
        for i, j in chosen[h]:
            assert i not in occupied[h] and j not in occupied[h+1]
            occupied[h].add(i)
            occupied[h+1].add(j)
            x, y = bases[h][i][0], bases[h+1][j][0]
            assert len(x) == len(y) and weight(x) == weight(y)
            by_degree[len(y)].append((i, j))
        for d, pairs in sorted(by_degree.items()):
            # Work on the original matrix. Both the row and column order
            # follow the eliminations. We only use the constant coefficient.
            rows, positions = map(list, zip(*pairs))
            v = [{t: matrix[j].get((i, ()), 0) % 5 for t, j in enumerate(positions)}
                 for i in rows]
            v = [{k: c for k, c in row.items() if c} for row in v]
            det = 1
            for i, row in enumerate(v):
                det = (det*row[i]) % 5
                for w in v[i+1:]:
                    if i in w:
                        a = (w[i]*pow(row[i], -1, 5)) % 5
                        for k, c in row.items():
                            w[k] = (w.get(k, 0)-a*c) % 5
            assert det and all(len(bases[h][i][0]) == d for i in rows)
            indices.append((h+1, d, rows, positions, det))
    assert len(indices) == 20
    for i, B in enumerate(bases):
        assert [b for k, b in enumerate(B) if k not in occupied[i]] == minimal[i]
    print("Disjoint pivot pairs", sum(map(len, chosen)))
    print("Nonzero minors mod 5, indexed by differential and degree",
          [(i, d, len(rows), det) for i, d, rows, _, det in indices])
    return indices


def check_signed(bases):
    """Compare the alternating character before doing any cancellations."""
    raw, expected = Counter(), Counter()
    for i, basis in enumerate(bases):
        for m, _ in basis:
            raw[len(m), weight(m)] += (-1)**i
    for (i, w), c in plucker().items():
        content = label(w)
        expected[sum(content)//3, content] += (-1)**i*c
    assert raw == expected


def selection(bases, raw, minimal, witnesses):
    """Indices and shifts for Gr36.Resolution.Selection. All indices start at zero."""
    from pathlib import Path
    import re

    # Compare our independent expansion against the literal Lean table.
    root = Path(__file__).resolve().parents[1]
    lean = (root / "StanleyConj/S6Gr36Quadrics.lean").read_text()
    lhs, rhs = lean.split("def lhs :", 1)[1].split("def rhs :", 1)
    pairs = re.findall(r"\((\d+), (\d+)\)", lhs)
    rows = re.findall(r"\[([^\[\]]+)\]", rhs.split("/--", 1)[0])
    assert len(pairs) == len(rows) == len(raw[0]) == 35
    for (a, b), r, f in zip(pairs, rows, raw[0]):
        p = {(0, (int(a), int(b))): 1}
        for sign, i, j in re.findall(r"\((true|false), (\d+), (\d+)\)", r):
            add(p, (0, (int(i), int(j))), -1 if sign == "true" else 1)
        assert p == f and lead(p) == lead(f)

    scales = [[(len(x), weight(x)) for x, _ in B] for B in bases]
    row, col, keep = [], [], []
    for n in range(len(raw)):
        blocks = [(d, rr, cc) for i, d, rr, cc, _ in witnesses if i == n+1]
        blocks.sort()
        row.append([i for _, rr, _ in blocks for i in rr])
        col.append([j for _, _, cc in blocks for j in cc])
        assert [scales[n][i] for i in row[n]] == [scales[n+1][j] for j in col[n]]
    row.append([])
    col.append([])
    for n, B in enumerate(bases):
        incoming, outgoing = set(row[n]), set(col[n-1]) if n else set()
        assert not incoming.intersection(outgoing)
        keep.append([i for i in range(len(B)) if i not in incoming | outgoing])
        assert [B[i] for i in keep[n]] == minimal[n]
    assert keep[0] == [0]
    print("Lean table matches all 35 quadrics. Selection verified in", len(keep), "terms")
    return {"grades": scales, "row": row, "col": col, "keep": keep}


def dump(path, raw, minimal, linear, relations, witnesses, indices):
    """Optional JSON. Entries are [row, sorted variables, numerator, denominator]."""
    import json

    def encode(f):
        return [[i, list(m), c.numerator, c.denominator] for (i, m), c in f.items()]

    data = {"selection": indices, "variables": TRIPLES, "minors": witnesses, "linear": linear,
            "expressions": {j: encode(f) for j, f in relations.items()}}
    for name, maps in [("schreyer", raw), ("minimal", minimal)]:
        data[name] = [[encode(f) for f in mat] for mat in maps]
    with open(path, "x") as dest:
        json.dump(data, dest, separators=(",", ":"))


def main():
    if not __debug__:
        raise RuntimeError("The exact checks require assertions. Disable Python optimization.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--dump", help="new JSON file for all raw and minimal polynomial maps")
    parser.add_argument("--flows", action="store_true", help="also compare the 26,732-flow calculation")
    args = parser.parse_args()
    bases, raw = build()
    check_signed(bases)
    minimal, maps, chosen = compress(bases, [[f.copy() for f in mat] for mat in raw])
    witnesses = pivot_minors(bases, raw, chosen, minimal)
    indices = selection(bases, raw, minimal, witnesses)
    compare(minimal, maps, args.flows)
    check_small_characteristics(bases, raw, minimal)
    linear, relations = quadratic_relations(raw[1], maps[1])
    if args.dump:
        dump(args.dump, raw, maps, linear, relations, witnesses, indices)


if __name__ == "__main__":
    main()
