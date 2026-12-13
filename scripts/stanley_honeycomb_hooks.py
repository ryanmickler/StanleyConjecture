"""Read Stanley hook multiplicities from a rigid integral hive.

The stdin format is the Pak–Vallejo hive, starting with [0] at the apex.
Use --tableau for the row format of stanley_tableau_hooks.py instead.
The caller supplies the multiplicity-one hypothesis. See
notes/stanley_8_5/canonical_diagram/interval_rule.md for the formula and proof.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
import json
import sys

from stanley_tableau_hooks import (
    _atom, _constraints, _dot, _echelon, _shapes, _transpose, _triangle, _weight, _width,
)


def _from_hive(hive):
    """Invert Pak–Vallejo's map by taking differences along two grid directions."""
    if not hive or tuple(hive[0]) != (0,):
        raise ValueError("Start the hive with [0]")
    x = []
    for j, row in enumerate(hive[1:], 1):
        if len(row) != j + 1 or any(type(v) is not int for v in row):
            raise ValueError("Hive row j needs j+1 integers")
        diff = [row[i] - hive[j - 1][i] for i in range(j)]
        diff.append(row[j] - hive[j - 1][j - 1])
        counts = tuple(a - b for a, b in zip(diff, [0] + diff))
        if min(counts) < 0:
            raise ValueError("Negative LR triangle entry")
        x.append(counts)
    return tuple(filter(any, x))


def _roots(x):
    """Extract a whole root density at once, even for a large stretch."""
    while x:
        atom = _atom(x)
        # A copy must fit in both the entries and every inequality slack.
        values = {(j, i): n for j, row in enumerate(x, 1) for i, n in enumerate(row)}
        ray = {(j, i): n for j, row in enumerate(atom, 1) for i, n in enumerate(row)}
        bounds = [values[u] // c for u, c in ray.items() if c]
        for form in _constraints(len(x)):
            slope = _dot(form, ray)
            if slope:
                bounds.append(_dot(form, values) // slope)
        copies = min(bounds)
        if copies <= 0:
            raise ValueError("A primitive ray does not fit. Check multiplicity one")
        yield tuple(filter(any, atom)), copies
        x = tuple(tuple(c - copies * d for c, d in zip(row, part))
                  for row, part in zip(x, atom))
        x = tuple(filter(any, x))


def _span(rows):
    """Return a basis of the span of sparse integer rows over the rationals."""
    return tuple(_echelon(rows, key=lambda x: x).values())


def _intersection(left, right):
    """Eliminate the first block in the span of (v,v) and (w,0)."""
    rows = [{(block, i): c for i, c in v.items() for block in (0, 1)} for v in left]
    rows.extend({(0, i): c for i, c in w.items()} for w in right)
    return tuple({i: c for (_, i), c in row.items()} for row in _span(rows)
                 if all(block == 1 for block, _ in row))


def _coordinates(height, s):
    """A coordinate records the side and source row. The target row is i-s."""
    return tuple((side, i) for side in range(3) for i in range(max(s, 0), height + s))


def _baseline(shapes, u, s):
    side, i = u
    return _width(shapes[side], i) - _width(shapes[side], i - s)


def _flag(shapes, vectors, coords, s):
    """Build the cumulative row spaces, in descending order of their jumps."""
    additions = defaultdict(list)
    for u in coords:
        additions[_baseline(shapes, u, s)].append({u: 1})
    for vector in vectors:
        k, t = _weight(next(iter(vector)))
        if t != s:
            continue
        row = {}
        for (side, a, i, b, m), coefficient in vector.items():
            shape = shapes[side]
            while _width(shape, i) == a and b < _width(shape, m):
                row[side, i] = coefficient
                i, m = i + 1, m + 1
        additions[k].append(row)

    space = ()
    for k in sorted(additions, reverse=True):
        larger = _span(space + tuple(additions[k]))
        if len(larger) > len(space):
            space = larger
            yield k, space


def _joint(flags, coords):
    """Keep attained jump tuples, their intersections and multiplicities."""
    full = tuple({u: 1} for u in coords)
    blocks = [((), full, len(full))]
    for flag in flags:
        next_blocks = []
        span = ()
        # Descending lexicographic order puts every strict dominator first.
        for label, space, _ in blocks:
            for k, level in flag:
                meet = level if len(space) == len(full) else _intersection(space, level)
                if not meet:
                    continue
                larger = _span(span + meet)
                if len(larger) > len(span):
                    next_blocks.append((label + (k,), meet, len(larger) - len(span)))
                    span = larger
                if len(span) == len(full):
                    break
            if len(span) == len(full):
                break
        if len(span) != len(full):
            raise ArithmeticError("Incomplete joint filtration")
        blocks = next_blocks
    return blocks


def _score(label, densities):
    return sum(a * b for a, b in zip(label, densities))


def _match(left, right):
    """Perfect matching of two equally sized lists under componentwise ≤."""
    neighbors = [[j for j, b in enumerate(right) if all(x <= y for x, y in zip(a, b))]
                 for a in left]
    owner = {}

    def augment(i, seen):
        for j in neighbors[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j], seen):
                    owner[j] = i
                    return True
        return False

    result = [None] * len(left)
    for i in range(len(left)):
        if not augment(i, set()):
            raise ArithmeticError("No boundary matching. Check multiplicity one")
    for j, i in owner.items():
        result[i] = j
    return result


def arm_intervals(triples, densities):
    """Yield (start, cut, stop) for any integral densities on the same support."""
    for b, p, c in triples:
        if len(densities) != len(p):
            raise ValueError("One density per primitive component is required")
        yield _score(b, densities), _score(p, densities), _score(c, densities)


def hook_count(triples, densities, arm):
    """Return (upper, lower) at a single arm without expanding the intervals."""
    upper = lower = 0
    for start, cut, stop in arm_intervals(triples, densities):
        upper += cut <= arm < stop
        lower += start <= arm < cut
    return upper, lower


def _corners(shapes, coords, s, k):
    """Project a row vector to the active minimal generators."""
    for side, i in coords:
        shape = shapes[side]
        a = _width(shape, i)
        if (i == 0 or a < _width(shape, i - 1)) and 0 <= a - k < _width(shape, i - s):
            yield (side, i), (side, a, i, a - k, i - s)


def _primitive_vectors(x):
    """A primitive component is a single box or splits in the dual orientation."""
    if sum(map(sum, x)) == 1:
        side = 0 if x[0][0] else 1
        for a, i in [(1, 0), (0, 1)]:
            yield {(side, a, i, 0, 0): 1, (2, a, i, 0, 0): 1}
        return
    dual = _transpose(x)
    roots = tuple(_roots(dual))
    if roots == ((dual, 1),):
        raise ValueError("Neither orientation splits. Check multiplicity one")
    for row in Honeycomb(dual, roots)._vectors():
        yield {(side, i, a, m, b): c for (side, a, i, b, m), c in row.items()}


class Honeycomb:
    """Compute the primitive component data once, independently of the densities."""

    @classmethod
    def from_hive(cls, hive):
        return cls(_from_hive(hive))

    @classmethod
    def from_tableau(cls, rows):
        return cls(_triangle(rows))

    def __init__(self, x, roots=None):
        self.shapes = _shapes(x)
        self.height = len(x)
        roots = tuple(_roots(x)) if roots is None else roots
        self.densities = tuple(n for _, n in roots)
        self.boundaries = tuple(_shapes(a) for a, _ in roots)
        self.rows = tuple(tuple(_primitive_vectors(a)) for a, _ in roots)

    def _blocks(self, coords, s):
        flags = [tuple(_flag(shapes, rows, coords, s))
                 for shapes, rows in zip(self.boundaries, self.rows)]
        return _joint(flags, coords)

    def _vectors(self):
        """Recover homogeneous corner rows for use inside a larger component."""
        weights = {_weight(next(iter(v)))[1] for rows in self.rows for v in rows}
        for s in sorted(weights):
            coords = _coordinates(self.height, s)
            levels = defaultdict(list)
            for label, space, _ in self._blocks(coords, s):
                levels[_score(label, self.densities)].extend(space)
            bottom = min(_baseline(self.shapes, u, s) for u in coords)
            space = ()
            for k in range(max(levels), bottom, -1):
                if k in levels:
                    space = _span(space + tuple(levels[k]))
                slots = dict(_corners(self.shapes, coords, s, k))
                if slots:
                    yield from _span({slot: v[u] for u, slot in slots.items() if u in v}
                                     for v in space)

    def intervals(self, leg):
        """Return coefficient triples (start, cut, stop) for a fixed leg."""
        if leg < 0:
            raise ValueError("Leg must be nonnegative")
        if leg >= self.height:
            return ()
        coords = _coordinates(self.height, -leg)
        starts = [tuple(_baseline(shapes, u, -leg) for shapes in self.boundaries)
                  for u in coords]
        stops = [tuple(_baseline(shapes, u, -leg - 1) for shapes in self.boundaries)
                 for u in coords]
        cuts = sorted(p for p, _, n in self._blocks(coords, -leg) for _ in range(n))
        left = _match(starts, cuts)
        right = _match(cuts, stops)
        return tuple((b, cuts[j], stops[right[j]]) for b, j in zip(starts, left))

    def counts(self):
        """Effective upper and lower counts for every type in the three shapes."""
        result = {}
        for leg in range(self.height):
            upper, lower = Counter(), Counter()
            for start, cut, stop in arm_intervals(self.intervals(leg), self.densities):
                lower.update(range(start, cut))
                upper.update(range(cut, stop))
            for arm in upper.keys() | lower.keys():
                result[arm, leg] = upper[arm], lower[arm]
        return dict(sorted(result.items()))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tableau", action="store_true", help="read rows of an LR tableau")
    parser.add_argument("--leg", type=int, help="print the interval rule for just this leg")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    model = Honeycomb.from_tableau(data) if args.tableau else Honeycomb.from_hive(data)
    if args.leg is None:
        print("arm leg upper lower")
        for (arm, leg), (upper, lower) in model.counts().items():
            print(arm, leg, upper, lower)
    else:
        triples = model.intervals(args.leg)
        print(json.dumps({"boundaries": model.boundaries, "densities": model.densities,
                          "coefficients": triples,
                          "intervals": list(arm_intervals(triples, model.densities))}))
