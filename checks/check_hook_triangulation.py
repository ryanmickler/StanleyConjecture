"""Run with python3 -B checks/check_hook_triangulation.py. Only the standard library is needed.

Enumerate every forward lattice point at n = 2,3 and test the cancellation
in the staircase triangulation. Distinct binary return tables with the same
margins give just one possible total. Compare the signed terms with the
cleared open forest formula by total margin and number of positive through
coordinates. The zero-through terms are kept separate.
"""
from collections import Counter
from itertools import product


def check(n):
    masks = list(product(range(2), repeat=n*n))

    def margins(P):
        return tuple(sum(P[i*n:i*n+n]) for i in range(n)) + tuple(
            sum(P[j::n]) for j in range(n))

    def staircase(m):
        # Intersection lengths of row and column intervals, respectively.
        a, b = list(m[:n]), list(m[n:])
        T = []
        for i in range(n):
            for j in range(n):
                z = min(a[i], b[j])
                a[i] -= z
                b[j] -= z
                T.append(z)
        assert not any(a+b)
        return tuple(T)

    def partner(P, m):
        T = staircase(m)
        assert margins(T) == m
        for e, z in enumerate(T):
            if z+P[e] >= 2:
                Q, R = list(P), list(T)
                Q[e] = 1-P[e]
                R[e] += P[e]-Q[e]
                m2 = margins(R)
                assert staircase(m2) == tuple(R)
                assert [x > 0 for x in m] == [x > 0 for x in m2]
                return tuple(Q), m2
        return None

    totals = set(map(margins, masks))
    raw, forest = Counter(), Counter()
    flows, fixed, pairs = 0, 0, 0
    for P in masks:
        for b in totals:
            m = tuple(x-y for x, y in zip(b, margins(P)))
            if min(m) < 0:
                continue
            flows += 1
            h = sum(x > 0 for x in m)
            raw[b,h] += (-1)**sum(P)
            other = partner(P, m)
            if other is None:
                fixed += 1
            else:
                Q, m2 = other
                assert partner(Q, m2) == (P, m)
                assert abs(sum(P)-sum(Q)) == 1
                assert tuple(x+y for x,y in zip(margins(Q),m2)) == b
                pairs += P < Q
    # Independent enumeration of all staircase faces, including the empty one.
    faces = Counter()
    for G in masks:
        E = [divmod(i,n) for i,k in enumerate(G) if k]
        if any(i < k and j > l for i,j in E for k,l in E):
            continue
        faces[len(E)] += 1
        h = len({i for i,j in E})+len({j for i,j in E})
        for P in masks:
            if any(x and y for x,y in zip(P,G)):
                continue
            b = margins(tuple(x+y for x,y in zip(P,G)))
            forest[b,h] += (-1)**sum(P)
    assert all(raw[k] == forest[k] for k in raw.keys() | forest.keys())
    assert fixed == sum(faces[j]*2**(n*n-j) for j in faces)
    assert flows == fixed+2*pairs
    print(f'n={n}: {flows} flows, {len(totals)} margins, {pairs} pairs, {fixed} unmatched, faces {sorted(faces.items())}')


if __name__ == '__main__':
    for n in (2,3):
        check(n)
