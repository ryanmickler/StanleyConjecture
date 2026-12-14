"""Compute Stanley hook counts directly from a multiplicity-one LR tableau.

Pass rows in French order (bottom to top) as a JSON list. Write 0 for each
inner-shape cell, followed by the letters of the skew filling in row order.
The caller supplies the multiplicity-one hypothesis. Output states are the
ones in the product, i.e. after flipping the recorded output labels.

See notes/stanley_8_5/canonical_diagram/tableau_splits.md for the proof of the split and pivot rules.
"""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from itertools import chain, repeat
from math import comb, gcd, lcm
import json
import sys


def _primitive(v):
    """Scale a nonzero sparse rational vector to a primitive integer vector."""
    scale = lcm(*(c.denominator for c in v.values()))
    whole = {i: int(c * scale) for i, c in v.items() if c}
    common = gcd(*whole.values())
    return {i: a // common for i, a in whole.items()}


def _echelon(vectors, key):
    """Sparse forward elimination in the specified column order."""
    basis = {}
    for vector in vectors:
        v = dict(vector)
        while v:
            p = min(v, key=key)
            if p not in basis:
                basis[p] = _primitive(v)
                break
            b = basis[p]
            a, c = b[p], v[p]
            v = {i: a * v.get(i, 0) - c * b.get(i, 0) for i in v.keys() | b.keys()}
            v = _primitive(v)
    return basis


def _triangle(rows):
    """The 0th entry of each row counts its inner-shape cells."""
    x = []
    for j, row in enumerate(rows, 1):
        if not row or any(type(i) is not int or not 0 <= i <= j for i in row):
            raise ValueError("Expected nonempty rows with entries from 0 to the row number")
        if list(row) != sorted(row):
            raise ValueError("Each row must be weakly increasing")
        freq = Counter(row)
        x.append(tuple(freq[i] for i in range(j + 1)))
    return tuple(x)


def _shapes(x):
    """Read μ, ν and λ from the triangle, omitting zero parts."""
    mu = tuple(row[0] for row in x if row[0])
    content = Counter()
    for row in x:
        content.update({i: n for i, n in enumerate(row) if i and n})
    return mu, tuple(content[i] for i in sorted(content)), tuple(map(sum, x))


def _constraints(r):
    """Pak–Vallejo column and lattice-word forms. Keys are (row, letter)."""
    for j in range(1, r):
        for i in range(1, j + 1):
            yield {(j, p): 1 for p in range(i)} | {(j + 1, p): -1 for p in range(i + 1)}
            yield {(q, i): 1 for q in range(i, j + 1)} | {
                (q, i + 1): -1 for q in range(i + 1, j + 2)
            }


def _dot(a, b):
    return sum(v * b.get(k, 0) for k, v in a.items())


def _atom(x, *, last=False):
    """Walk from x to a primitive ray by making more inequalities tight."""
    v = {(j, i): n for j, row in enumerate(x, 1) for i, n in enumerate(row) if n}
    forms = list(_constraints(len(x)))
    while v:
        # Coordinates outside the support are already fixed to zero.
        active = []
        for form in forms:
            value = _dot(form, v)
            if value < 0:
                raise ValueError("Column or lattice-word inequality violated")
            if value == 0:
                active.append({k: a for k, a in form.items() if k in v})
        basis = _echelon(active, key=lambda k: k)
        free = sorted(v.keys() - basis.keys())
        if len(free) == 1:
            v = _primitive(v)
            return tuple(tuple(v.get((j, i), 0) for i in range(j + 1))
                         for j in range(1, len(x) + 1))
        # Fix one free coordinate to 1 and the others to 0. Subtract this
        # direction until an entry or slack reaches zero.
        direction = {free[-1 if last else 0]: 1}
        for p in sorted(basis, reverse=True):
            row = basis[p]
            direction[p] = -Fraction(_dot(row, direction), row[p])
        direction = _primitive(direction)
        steps = [Fraction(v[i], d) for i, d in direction.items() if d > 0]
        for form in forms:
            d = _dot(form, direction)
            if d > 0:
                steps.append(Fraction(_dot(form, v), d))
        step = min(steps)
        v = _primitive({i: n - step * direction.get(i, 0) for i, n in v.items()})
    raise ValueError("The empty tableau has no primitive ray")


def _split(x):
    """Separate a single primitive summand, or return None for an atom."""
    a = _atom(x)
    if a == x:
        return None
    b = tuple(tuple(c - d for c, d in zip(row, part)) for row, part in zip(x, a))
    if any(c < 0 for row in b for c in row):
        raise ValueError("Primitive summand does not fit. Check multiplicity one")
    return tuple(filter(any, a)), tuple(filter(any, b))


def _transpose(x):
    """LR transposition via the recording tableau of the transposed standardization.

    Azenhas, Conflitti and Mamede, Corollary 4.4. For the top-to-bottom,
    left-to-right row word, reversing gives the transposed column word.
    """
    _, nu, lam = _shapes(x)
    cells = [(j, col, i) for j, row in enumerate(x)
             for col, i in enumerate(chain.from_iterable(repeat(i, n) for i, n in enumerate(row)))
             if i]
    # Number equal letters by decreasing row and increasing column.
    # Use actual standard labels to avoid ties when transposing.
    order = sorted(cells, key=lambda c: (c[2], -c[0], c[1]))
    labels = {cell: k for k, cell in enumerate(order)}
    word = sorted(cells, key=lambda c: (c[0], -c[1]))
    insertion, ends = [], []
    for cell in word:
        u = labels[cell]
        for j, row in enumerate(insertion):
            i = bisect_right(row, u)
            if i == len(row):
                row.append(u)
                ends.append(j)
                break
            u, row[i] = row[i], u
        else:
            ends.append(len(insertion))
            insertion.append([u])

    # Reverse row insertion with the same recording tableau and the canonical
    # straight filling of shape νᵗ. This gives the transposed column word.
    def conjugate(shape):
        return tuple(sum(a > i for a in shape) for i in range(max(shape, default=0)))

    if tuple(map(len, insertion)) != conjugate(nu):
        raise ValueError("Rectification does not have the prescribed content")
    canonical = [[i] * len(row) for i, row in enumerate(insertion, 1)]
    out = [[0] * a for a in conjugate(lam)]
    for (r, c, _), j in zip(reversed(word), reversed(ends)):
        u = canonical[j].pop()
        for k in range(j - 1, -1, -1):
            row = canonical[k]
            i = bisect_left(row, u) - 1
            u, row[i] = row[i], u
        out[c][r] = u
    return _triangle(out)

# Slots (side, a, i, b, m) store the coefficient of x^b y^m at the
# minimal outside monomial x^a y^i of one of the three shapes.
def _weight(slot):
    _, a, i, b, m = slot
    return a - b, i - m


def _width(shape, i):
    return shape[i] if i < len(shape) else 0


def _binomial(n, k):
    """Integer binomial coefficient, allowing negative upper index."""
    return comb(n, k) if n >= 0 else (-1) ** k * comb(k - n - 1, k)


def _jet(c, b, own, other, source):
    """Interpolate one monomial at root c with zero jet at the other root."""
    # At 0, expand x^b (x-1)^(source-other) to order own, then
    # multiply by (x-1)^other. At 1 use z=x-1 and multiply by x^other.
    n = source - other
    for k in range(own - b):
        coeff = _binomial(n, k)
        if not coeff:
            continue
        if c == 0:
            coeff *= (-1) ** ((n - k) % 2)
            shift, power = b + k, other
        else:
            shift, power = other, b + k
        for j in range(power + 1):
            yield shift + j, coeff * comb(power, j) * (-1) ** (power - j)


def _lift(vector, c, shapes, opposite):
    """Copy coefficients up constant-width runs, then interpolate at 0 and 1."""
    result = Counter()
    for (side, a, i, b, m), coefficient in vector.items():
        shape, other = shapes[side], opposite[side]
        while b < _width(shape, m) and _width(shape, i) == a:
            source = _width(other, i)
            if i == 0 or a + source < _width(shape, i - 1) + _width(other, i - 1):
                for j, value in _jet(c, b, shape[m], _width(other, m), source):
                    result[side, a + source, i, j, m] += coefficient * value
            i += 1
            m += 1
    return {slot: v for slot, v in result.items() if v}


def _join(left, right):
    """Combine two child lists and keep the first nonzero weight of each pivot."""
    children = left, right
    shapes = list(map(_shapes, children))
    vectors = (_lift(v, c, shapes[c], shapes[1 - c])
               for c, child in enumerate(children) for v in _vectors(child))
    key = lambda slot: (_weight(slot), slot)
    for p, row in _echelon(vectors, key).items():
        yield {s: a for s, a in row.items() if _weight(s) == _weight(p)}


def _vectors(x):
    """Return homogeneous integer rows for the tableau, one per eventual hook."""
    if not x:
        return
    if sum(map(sum, x)) == 1:
        side = 0 if x[0][0] else 1
        for a, i in [(1, 0), (0, 1)]:
            yield {(side, a, i, 0, 0): 1, (2, a, i, 0, 0): 1}
        return
    split = _split(x)
    if split:
        yield from _join(*split)
        return
    split = _split(_transpose(x))
    if not split:
        raise ValueError("Neither orientation splits. Check multiplicity one")
    for vector in _join(*split):
        yield {(side, i, a, m, b): v for (side, a, i, b, m), v in vector.items()}


def hook_counts(rows):
    """Return {(arm, leg): (upper, lower)} for a supplied unique LR tableau."""
    x = _triangle(rows)
    shapes = _shapes(x)
    total = Counter()
    for shape in shapes:
        for i, width in enumerate(shape):
            for j in range(width):
                total[width - j - 1, sum(t > j for t in shape[i + 1:])] += 1

    upper, lower = Counter(), Counter()
    for v in _vectors(x):
        k, s = _weight(next(iter(v)))
        if k > 0 and s <= 0:
            lower[k - 1, -s] += 1
        elif k <= 0 and s > 0:
            upper[-k, s - 1] += 1
        else:
            raise ArithmeticError("Unexpected pivot weight")
    if upper + lower != total or sum(upper.values()) != sum(shapes[2]):
        raise ArithmeticError("Hook multiplicities do not match the three shapes")
    return {p: (upper[p], lower[p]) for p in sorted(total)}


if __name__ == "__main__":
    counts = hook_counts(json.load(sys.stdin))
    print("arm leg upper lower")
    for (arm, leg), (upper, lower) in counts.items():
        print(arm, leg, upper, lower)
