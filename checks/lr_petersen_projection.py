"""Run python3 -B checks/lr_petersen_projection.py.

Enumerate Gr(3,6) over F2 and F3, including the two transverse lifts.
Check the wall calculation with the 42 standard chains, independently
of the ordered cover. Coefficients are exact integers.
"""
from collections import Counter
from itertools import combinations, product
from math import prod

triples = list(combinations(range(6), 3))
pivot = (0, 1, 5)
adjacent = [s for s in triples if len(set(s) & set(pivot)) == 2]


def minor(rows, cols):
    (a,b,c), (d,e,f), (g,h,i) = ([row[j] for j in cols] for row in rows)
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def project(rows, q):
    a,b,c = [minor(rows, (0,1,i)) % q for i in (2,5,4)]
    if b or c:
        t = pow(c or b, -1, q)
        return a*t % q, b*t % q, c*t % q


def planes(q):
    for pivots in triples:
        free = [(i,j) for i,k in enumerate(pivots) for j in range(k+1,6)
                if j not in pivots]
        for vals in product(range(q), repeat=len(free)):
            rows = [[int(j == k) for j in range(6)] for k in pivots]
            for (i,j), val in zip(free, vals):
                rows[i][j] = val
            yield rows


def check_bundle(q):
    counts = Counter(project(rows, q) for rows in planes(q))
    outside = counts.pop(None)
    assert len(counts) == q*q + q and set(counts.values()) == {q**7}
    e = [[int(i == j) for j in range(6)] for i in range(6)]
    a = [e[0], e[1], e[5]]
    for t in range(q):
        b = [[x+t*y for x,y in zip(e[i], e[i+2])] for i in (0,1)] + [e[4]]
        assert project(a,q) == (0,1,0) and project(b,q) == (0,0,1)
        assert (minor(b,(2,3,4)) % q != 0) == (t != 0)
    print(q, 'ballot lines', len(counts), 'per fibre', q**7, 'outside', outside)


def chains(s):
    if s == (3,4,5):
        yield {s}
    for i,x in enumerate(s):
        if x+1 < 6 and x+1 not in s:
            for tail in chains(s[:i]+(x+1,)+s[i+1:]):
                yield tail | {s}


omitted = [set(triples)-chain for chain in chains((0,1,2))]
assert len(omitted) == 42


def check_wall():
    # Evaluate the degree-ten identity by the chain degeneration.
    # Also check the two restrictions before specializing to trace zero.
    for v in product(range(-2,3), repeat=5):
        w = v + (-sum(v),)
        u = {s:sum(w[i] for i in s) for s in triples}
        x = u[pivot]
        degree = lambda t: sum(prod(t+u[s] for s in m) for m in omitted)
        assert degree(-x) == (-2*x)*prod(-x-u[s] for s in adjacent)
        assert degree(x) == (2*x)*prod(x+u[s] for s in adjacent)
        assert degree(0) == 2*x*prod(u[s] for s in adjacent)
    w = (-1,1,3,-3,-1,1)
    half = [sum(w[i] for i in s) for s in [pivot]+adjacent]
    assert prod(half) == -405
    assert -sum(prod(sum(w[i] for i in s) for s in m) for m in omitted) == 810
    print('3125 trace-zero weights, physical half', half, 'ambient degree 810')


if __name__ == '__main__':
    check_bundle(2)
    check_bundle(3)
    check_wall()
