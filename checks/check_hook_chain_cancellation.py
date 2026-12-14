"""Check the repeated-edge cancellation of hook_chain_cancellation.md.

Run python3 -B checks/check_hook_chain_cancellation.py from the repository root.
It uses the standard library and the sibling script
check_flow_plucker_resolution.py, which supplies flow_tor.

For n = 2, 3, every feasible vector of total margins and every form degree
0 <= p <= 2n - 1, build the conormal complex reduced modulo the variables, in
the logarithmic form of the Euler contraction model of one_vertex_resolution.md,
§7. Cancel the Euler contraction pairs, then the repeated-edge pairs of the
staircase matching with the corrected differential of §3 of the note. Check
that d² = 0 at each stage, that each matched entry is a signed unit and that
every other deletion from an upper member into a lower member raises the
staircase cost. Compare the homology ranks, which give the Tor of the conormal
ring L, with the ranks before the repeated-edge cancellation for n = 2 and with
flow_tor for n = 3. Check that the retained generators agree with the counts by
staircase faces, and check the example of §5 of the note. For n = 2, ..., 5
print the counts by staircase faces.

On 14 December 2026 the run reported 8 and 8,614 cancelled pairs of flows,
Tor of total dimension 36 and 2,176 in homological degrees 0 to n², and
1,480 changed retained columns at n = 3.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

from check_flow_plucker_resolution import add, delta, flow_tor, rational_rank, supports


def through_table(n, margin):
    """The staircase representative is the overlap of the two partitions."""
    r, c = list(margin[:n]), list(margin[n:])
    entries = []
    for i in range(n):
        for j in range(n):
            x = min(r[i], c[j])
            r[i] -= x
            c[j] -= x
            entries.append(x)
    assert not any(r + c)
    return tuple(entries)


def matching(n, b, masks):
    """Select the first repeated edge and certify a strict cost on other arrows."""
    def cost(a):
        return sum((n - e // n) * (n - e % n) * v for e, v in enumerate(a))

    live, tables, pairs = {}, {}, {}
    for s, w in masks:
        m = tuple(x - y for x, y in zip(b, w))
        if min(m) < 0:
            continue
        live[s] = tuple(i for i, v in enumerate(m) if v)
        t = through_table(n, m)
        a = tuple(v + (e in s) for e, v in enumerate(t))
        tables[s] = a
        e = next((e for e, x in enumerate(a) if x >= 2), None)
        if e is not None and e in s:
            pairs[s] = tuple(i for i in s if i != e)
    lower = set(pairs.values())
    assert len(pairs) == len(lower) and lower.isdisjoint(pairs)
    for s, a in tables.items():
        assert (max(a) > 1) == (s in pairs or s in lower)
    for s, low in pairs.items():
        assert tables[s] == tables[low] and live[s] == live[low]
        for _, t in delta(s):
            if t in lower and t != low:
                assert cost(tables[t]) > cost(tables[s])
    return live, pairs


def reduced_complex(n, live, p):
    """Logarithmic contraction model, with the kernel used directly for p >= n."""
    maps, degrees, vertical = {}, {}, {}
    for s, h in live.items():
        for j in (range(p + 1) if p < n else (p,)):
            for t in combinations(h if p < n else h[1:], j):
                a = (s, t)
                degrees[a] = len(s) + 2*n - 1 - 2*p + j
                col = maps[a] = {}
                if p < n:
                    for sign, f in delta(t):
                        add(col, (s, f), (-1)**len(s) * sign)
                    if t and t[0] == h[0]:
                        vertical[a] = (s, t[1:])
                for sign, u in delta(s):
                    if p < n:
                        add(col, (u, t), sign)
                    else:
                        first = live[u][0]
                        for coeff, f in delta((h[0],) + t):
                            if first not in f:
                                add(col, (u, f), sign * coeff)
    return maps, degrees, vertical


def check_square(maps, degrees):
    for a, col in maps.items():
        square = {}
        for b, i in col.items():
            assert degrees[b] + 1 == degrees[a]
            for c, j in maps[b].items():
                add(square, c, i*j)
        assert not square


def cancel(maps, pairs):
    """Compute the quotient by upper generators and their actual boundaries."""
    upper = {b: a for a, b in pairs.items()}
    assert len(upper) == len(pairs) and upper.keys().isdisjoint(pairs)
    for a, b in pairs.items():
        assert abs(maps[a][b]) == 1
    active = set()

    @cache
    def project(b):
        if b in pairs:
            return {}
        if b not in upper:
            return {b: 1}
        assert b not in active
        active.add(b)
        col = maps[upper[b]]
        v = {}
        for c, x in col.items():
            if c != b:
                for d, y in project(c).items():
                    add(v, d, -col[b] * x * y)
        active.remove(b)
        return v

    for b in upper:
        project(b)
    result = {}
    for a, col in maps.items():
        if a in pairs or a in upper:
            continue
        v = result[a] = {}
        for b, x in col.items():
            for c, y in project(b).items():
                add(v, c, x*y)
    project.cache_clear()
    return result


def homology(maps, degrees):
    cols = defaultdict(list)
    for a, col in maps.items():
        cols[degrees[a]].append(col)
    rank = {i: rational_rank(v) for i, v in cols.items()}
    return +Counter({i: len(v) - rank[i] - rank.get(i+1, 0) for i, v in cols.items()})


def face_counts(n):
    """Count chains with exactly r occupied rows and c occupied columns."""
    faces = 2**(n*n)
    generators = n * faces
    for r in range(1, n + 1):
        for c in range(1, n + 1):
            for d in range(min(r, c)):
                edges = r + c - 1 - d
                paths = comb(edges - 1, d) * comb(edges - 1 - d, r - 1 - d)
                copies = comb(n, r) * comb(n, c) * paths * 2**(n*n - edges)
                faces += copies
                generators += copies * 2**(r+c-1)
    return faces, generators


def check(n):
    masks = []
    for i in range(n*n+1):
        for s in combinations(range(n*n), i):
            w = tuple(sum(e // n == j for e in s) for j in range(n))
            w += tuple(sum(e % n == j for e in s) for j in range(n))
            masks.append((s, w))
    totals = sorted(set(w for _, w in masks))
    raw, short, tor = Counter(), Counter(), Counter()
    flow_count = matched = changed = 0
    first_error = None
    reference = {}
    for b in totals:
        live, pairs = matching(n, b, masks)
        flow_count += len(live)
        matched += len(pairs)
        for p in range(2*n):
            maps, degrees, vertical = reduced_complex(n, live, p)
            check_square(maps, degrees)
            maps = cancel(maps, vertical)
            check_square(maps, degrees)
            raw.update(degrees[a] for a in maps)
            toggles = {}
            for s, t in maps:
                if s in pairs:
                    low = pairs[s]
                    sign = next(i for i, u in delta(s) if u == low)
                    assert maps[s, t][low, t] == sign
                    toggles[s, t] = (low, t)
            small = cancel(maps, toggles)
            check_square(small, degrees)
            short.update(degrees[a] for a in small)
            betti = homology(small, degrees)
            if n == 3:
                rep = tuple(sorted(b[:n]) + sorted(b[n:]))
                if (rep, p) not in reference:
                    reference[rep, p] = flow_tor(supports(rep), p)
                assert betti == reference[rep, p]
            else:
                assert betti == homology(maps, degrees)
            tor.update(betti)
            if n == 3 and b == (0, 2, 2, 1, 2, 1) and p == 0:
                assert toggles[(5, 7), ()] == ((5,), ())
                assert maps[(4, 5), ()] == {((5,), ()): 1, ((4,), ()): -1}
                assert small[(4, 5), ()] == {((7,), ()): 1, ((4,), ()): -1}
            # Simply deleting matched rows and columns omits the path terms.
            for a, col in small.items():
                naive = {t: i for t, i in maps[a].items() if t in small}
                if col == naive:
                    continue
                changed += 1
                if first_error is None:
                    square = {}
                    for t, i in naive.items():
                        for c, j in maps[t].items():
                            if c in small:
                                add(square, c, i*j)
                    if square:
                        first_error = b, p, a, square
    assert (flow_count - 2*matched, sum(short.values())) == face_counts(n)
    expected = {2: [1, 9, 16, 9, 1], 3: [1, 27, 108, 328, 624, 624, 328, 108, 27, 1]}
    assert tor == Counter(dict(enumerate(expected[n])))
    if n == 3:
        assert first_error == ((0, 2, 2, 1, 2, 1), 0, ((4, 5), ()), {((), ()): -1})
    print(f"n={n}: {len(totals)} totals, {flow_count} flows, {matched} flow pairs")
    for name, arr in (("before", raw), ("after", short), ("Tor", tor)):
        print(name, sum(arr.values()), [arr[i] for i in range(max(arr)+1)])
    print("Changed retained columns:", changed, "first naive square error:", first_error)


if __name__ == "__main__":
    for size in (2, 3):
        check(size)
    for size in range(2, 6):
        print("Face counts", size, face_counts(size))
