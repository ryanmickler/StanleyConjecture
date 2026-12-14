#!/usr/bin/env python3
"""Exact computation of the four-column tangent-cone ideal through degree three.

Checks notes/inprogress/macdonald_flow_polytope/four_tall_columns.md, §§3-4.
The first input is μ = (2,2,1^k), of capacity s = 2, and λ/ν is a vertical
strip in four columns, each gaining at least two cells. After removing
smooth factors and linear equations, J is the remaining ideal of the
tangent cone of the union correspondence in the polynomial ring S (§1 of
the note).

Statement. For ordinary degrees d = 1, 2, 3 the script computes, in each
weight that occurs in S_d, the space J_d of lowest parts of relations on
the two copies of H, using every monomial of length at least d (§3). It
counts the dimensions of S_{d-2}J_2, of J_d and of (S/J)_d, and it checks
that the equations listed in §2 of the note lie in the computed spaces.
Permutations of rows and columns reduce the computation to weights with
sorted entries; the blocks and terms are counted after this reduction, and
the dimensions include the orbit multiplicities. The argument that this
finds every initial relation in these degrees is written in §3 of the note.
Arithmetic is integer elimination with exact division over ℚ.

Command, from the repository root:

    python3 -B checks/check_flow_four_columns.py

The script takes no options, uses only the Python 3 standard library, and
stops unless assertions are enabled. On 14 December 2026 it took under ten
seconds.

Expected output (blocks, terms including corrections, dim S_{d-2}J_2,
dim J_d and dim (S/J)_d):

    degree 1: 10 blocks, 10 terms, quadratic span 0, ideal 0, quotient 70
    degree 2: 72 blocks, 549 terms, quadratic span 184, ideal 184, quotient 2301
    degree 3: 386 blocks, 20353 terms, quadratic span 11432, ideal 11484, quotient 48156
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod

# Slots 0..33 are B, A (cofactor indexing), U, V. Slots 34..67 are
# their velocities D, E, h, k. Slots 68, 69 are c and sigma.
N = 4
SITES = range(N)
OFFSET = 34
C, SIGMA = 68, 69
ZERO = (0,)*8
ONES = (1,)*8


def weights():
    """Eight endpoint counts, V exponent and divided-difference order."""
    sites = [tuple(int(k in (i, j+4)) for k in range(8))
             for i, j in product(SITES, repeat=2)]
    for order in (0, 1):
        for site in sites:
            yield site + (0, order)
        for site in sites:
            yield tuple(1-x for x in site) + (-1, order)
        yield ONES + (-2, order)
        yield ZERO + (1, order)
    yield ONES + (-1, 3)
    yield ZERO + (0, -2)


WEIGHTS = tuple(weights())


def weight(m):
    return tuple(map(sum, zip(*(WEIGHTS[j] for j in m))))


def canonical(w):
    return list(w[:4]) == sorted(w[:4]) and list(w[4:8]) == sorted(w[4:8])


def orbit_size(w):
    return prod(24//prod(factorial(v) for v in Counter(w[j:j+4]).values())
                for j in (0, 4))


def blocks(d):
    groups = defaultdict(list)
    for m in combinations_with_replacement(range(70), d):
        w = weight(m)
        if canonical(w):
            groups[w].append(m)
    return groups


@lru_cache(None)
def matrices(a, b, counts):
    """Enumerate cofactor and original sites with signed margins counts."""
    if not a+b:
        return ((),) if not any(counts) else ()
    out = []
    for k in range(16):
        diff = tuple(y+(1 if a else -1)*x for x, y in zip(WEIGHTS[k][:8], counts))
        i = k+16 if a else k
        a1, b1 = (a-1, b) if a else (0, b-1)
        if max(diff) > b1 or min(diff) < -a1:
            continue
        for m in matrices(a1, b1, diff):
            if m and (m[0] >= 16) == bool(a) and m[0] < i:
                continue
            out.append((i,)+m)
    return tuple(out)


def unmarked(w, two_roots):
    """Forget velocity choices. Return a multiset of letters and the c power."""
    n = sum(w[:4])
    for a in range(n//3+1):
        for p in range((n-3*a)//4+1):
            for g in range((n-3*a-4*p)//4+1 if two_roots else 1):
                b = n-3*a-4*p-4*g
                q = w[8]+a+2*p+g
                if q < 0 or a+b+p+q+3*g < w[9]:
                    continue
                r = tuple(x-a-p-g for x in w[:8])
                if min(r) < -a or max(r) > b:
                    continue
                for m in matrices(a, b, r):
                    yield tuple(sorted(m+(32,)*p+(33,)*q)), g


def monomials(w):
    """Every ordinary length in one weight, including higher corrections."""
    for m, g in unmarked(w, True):
        counts = tuple(Counter(m).items())
        for marks in product(*(range(h+1) for _, h in counts)):
            twice = sum(marks)+3*g-w[9]
            if twice < 0 or twice % 2:
                continue
            term = (C,)*g+(SIGMA,)*(twice//2)
            for (i, h), t in zip(counts, marks):
                term += (i,)*(h-t)+(i+OFFSET,)*t
            yield tuple(sorted(term))


def add(f, k, a):
    v = f.get(k, 0)+a
    if v:
        f[k] = v
    else:
        f.pop(k, None)


def det(offset, rows, cols):
    for p in permutations(range(len(rows))):
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        yield (-1)**inversions, tuple(offset+4*i+cols[p[k]] for k, i in enumerate(rows))


def complement(indices):
    return tuple(i for i in SITES if i not in indices)


def hook():
    """The inhomogeneous equations of one hook, before degeneration."""
    for i, j in product(SITES, repeat=2):
        f = {(16+i*4+j, 33): 1}
        for t, m in det(0, complement((i,)), complement((j,))):
            f[m] = -(-1)**(i+j)*t
        yield f
        for transpose in (False, True):
            if i == j == 3 and transpose:
                continue  # the two traces agree
            f = {(32, 33): -1} if i == j else {}
            for k in SITES:
                pos = (4*k+i, 16+4*k+j) if transpose else (4*i+k, 16+4*j+k)
                f[pos] = 1
            yield f
    for rows, cols in product(combinations(SITES, 2), repeat=2):
        f = dict((m, t) for t, m in det(16, rows, cols))
        for t, m in det(0, complement(rows), complement(cols)):
            f[m+(32,)] = -(-1)**(sum(rows)+sum(cols))*t
        yield f


def lead(m):
    return -len(m), m


def initial(f):
    k = min(map(len, f))
    return {m: v for m, v in f.items() if len(m) == k}


def primitive(f):
    g = gcd(*f.values())
    return {k: v//g for k, v in f.items()} if g > 1 else f


def insert(base, row):
    """Integer elimination. Return True if the row increases rational rank."""
    while row:
        m = max(row, key=lead)
        if m not in base:
            base[m] = row
            return True
        pivot = base[m]
        a, b = pivot[m], row[m]
        if a != 1:
            row = {k: v*a for k, v in row.items()}
        for k, v in pivot.items():
            add(row, k, -b*v)
        row = primitive(row)
    return False


def multiply(f, z):
    return {tuple(sorted(m+z)): v for m, v in f.items()}


HOOK_LEADS = defaultdict(list)
for equation in hook():
    HOOK_LEADS[max(equation, key=lead)].append(equation)


@lru_cache(None)
def one_basis(w):
    """All multiples of the one-root equations in this weight."""
    base = {}
    for m, _ in unmarked(w, False):
        for i, j in combinations(range(len(m)), 2):
            for f in HOOK_LEADS.get((m[i], m[j]), ()):
                insert(base, multiply(f, m[:i]+m[i+1:j]+m[j+1:]))
    return base


@lru_cache(None)
def normal(m):
    if len(m) < 2:
        return {m: 1}
    row = one_basis(weight(m)).get(m)
    if not row:
        return {m: 1}
    result = {}
    for n, a in row.items():
        if n != m:
            for h, b in normal(n).items():
                value, remainder = divmod(-a*b, row[m])
                assert not remainder  # exact for these blocks
                add(result, h, value)
    return result


def letter(r, i):
    """Multiply by twice an average or velocity, with root parameter r = 1."""
    result = {}
    for (a, b), coeff in r.items():
        for m, t in normal(tuple(sorted(a+(i % OFFSET,)))).items():
            add(result, (m, b), coeff*t)
        for m, t in normal(tuple(sorted(b+(i % OFFSET,)))).items():
            add(result, (a, m), coeff*t*(1 if i < OFFSET else -1))
    return result


def scalar(r):
    """Multiply by twice c from the trace identity, with sigma = 1."""
    result = {}
    for i, j, sign in [(16+l, 34+l, 1) for l in range(16)]+[(33, 66, -1), (32, 67, -2)]:
        for k, v in letter(letter(r, i), j).items():
            add(result, k, v*sign)
    return result


def evaluate(m):
    result = {((), ()): 1}
    for i in m:
        if i < C:
            result = letter(result, i)
        elif i == C:
            result = scalar(result)
    return result


def relation(base, col, track):
    """Track a column dependence over Q by fraction-free elimination."""
    while col:
        i = max(col)
        if i not in base:
            base[i] = col, track
            return None
        row, earlier = base[i]
        a, b = row[i], col[i]
        g = gcd(a, b)
        a, b = a//g, b//g
        if a != 1:
            col = {k: v*a for k, v in col.items()}
            track = {k: v*a for k, v in track.items()}
        for k, v in row.items():
            add(col, k, -b*v)
        for k, v in earlier.items():
            add(track, k, -b*v)
        g = gcd(*track.values())
        if g > 1:
            col = {k: v//g for k, v in col.items()}
            track = {k: v//g for k, v in track.items()}
    return track


def computed(terms, d):
    # Longest first. A dependence ending in degree d yields an initial form.
    if len(terms) == 1:
        return  # every coordinate is nonzero in the function field
    base = {}
    for m in terms:
        f = relation(base, evaluate(m), {m: 1})
        if f and len(m) == d:
            # Evaluation doubled each coordinate other than sigma.
            power = min(len(z)-z.count(SIGMA) for z in f)
            yield primitive({z: v*2**(len(z)-z.count(SIGMA)-power) for z, v in f.items()})


def proposed():
    """The lists in the four-column note in order of degree."""
    for f in hook():
        low = initial(f)
        yield low
        polar = {}
        for (i, j), v in low.items():
            add(polar, (i, j+OFFSET), v)
            add(polar, (j, i+OFFSET), v)
        yield polar
    yield {(C, SIGMA): 1, (32, 67): 4, (33, 66): 2,
           **{(16+i, 34+i): -2 for i in range(16)}}
    for i in [*range(16, 32), 33]:
        yield {(i, C): 1}
    for n in (2, 3):
        for a, b in product(combinations(SITES, n), repeat=2):
            eq = {}
            for t, m in det(50, a, b):
                add(eq, m+((67,) if n == 2 else ()), 4*t)
            for t, m in det(0, complement(a), complement(b)):
                add(eq, m+((C,) if n == 2 else (32, C)), (-1)**(sum(a)+sum(b))*t)
            yield eq


def multiples(d, equations, base):
    for f in equations:
        m = next(iter(f))
        assert all(weight(t) == weight(m) and len(t) == len(m) for t in f)
        if len(m) <= d:
            for z in combinations_with_replacement(range(70), d-len(m)):
                w = weight(m+z)
                if canonical(w):
                    insert(base[w], multiply(f, z))
    return sum(len(v)*orbit_size(w) for w, v in base.items())


def verify(d):
    groups = blocks(d)
    pro = list(proposed())
    assert len(pro) == 236
    n = comb(69+d, d)
    assert sum(len(ms)*orbit_size(w) for w, ms in groups.items()) == n
    expected = defaultdict(dict)
    low = multiples(d, pro[:184], expected)
    total = multiples(d, pro[184:], expected)
    count = 0
    for w, ms in groups.items():
        terms = sorted((m for m in monomials(w) if len(m) >= d), key=lead)
        assert set(ms) == {m for m in terms if len(m) == d}
        assert len(set(terms)) == len(terms)
        assert all(weight(m) == w for m in terms)
        count += len(terms)
        actual = {}
        for f in computed(terms, d):
            insert(actual, initial(f))
        assert len(actual) == len(expected[w]), (w, len(actual), len(expected[w]))
        for f in expected[w].values():
            assert not insert(actual, f)
    print(f"degree {d}: {len(groups)} blocks, {count} terms, quadratic span {low}, "
          f"ideal {total}, quotient {n-total}")
    return len(groups), count, low, total, n-total


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    assert verify(1) == (10, 10, 0, 0, 70)
    assert verify(2) == (72, 549, 184, 184, 2301)
    assert verify(3) == (386, 20353, 11432, 11484, 48156)
    assert 70*184-11432 == 1448 and 11484-11432 == 52
