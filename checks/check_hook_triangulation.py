"""Exact finite check of the cancellation in the bounded hook polytope P_{n,1,1}.

Run with python3 -B checks/check_hook_triangulation.py at the repository root. Only the
standard library is needed.

For n = 2 and n = 3 the script enumerates every integral forward flow: a binary direct
mask P and nonnegative through margins m such that the total margins of P and m are the
margins of a binary table. Distinct binary return tables with the same margins give one
total, so each flow is counted once. The script writes m as a table on its face of the
staircase triangulation and applies the sign-reversing involution that toggles the
direct bit at the first box where the combined table has an entry of at least two. It
checks that the involution is an involution, that it changes the mask size by one, and
that it preserves the total margins and the set of positive through coordinates. It then
compares the signed counts, for each total margin and each number h of positive through
coordinates (h = 0 included), with an independent enumeration of the staircase faces and
of the direct masks in their complements. It also checks that the unpaired flows are
counted by the faces and complementary masks. The printed counts are those recorded in
section 7 of notes/inprogress/macdonald_flow_polytope/hook_triangulation.md.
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
