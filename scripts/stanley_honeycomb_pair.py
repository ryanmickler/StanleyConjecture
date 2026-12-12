"""One arm and leg query by root densities and signed boundary matrices.

Run python3 scripts/stanley_honeycomb_pair.py ARM LEG < hive.json
or pass --tableau for the input format of stanley_tableau_hooks.py.
Assumes a rigid integral hive with partition boundary.
"""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
import json
import sys

from stanley_tableau_hooks import _dot, _echelon, _primitive, _shapes, _transpose, _triangle, _width
from stanley_honeycomb_hooks import _from_hive, _intersection, _roots, _span


def _kernel(indices, constraints):
    """Nullspace in the listed coordinates, with all other coordinates zero."""
    allowed = set(indices)
    basis = _echelon(({i: c for i, c in v.items() if i in allowed and c}
                      for v in constraints), key=lambda i: i)
    for i in indices:
        if i not in basis:
            x = {i: 1}
            for j in sorted(basis, reverse=True):
                x[j] = -Fraction(_dot(x, basis[j]), basis[j][j])
            yield _primitive(x)


def _eligible(shapes, height, arm, leg):
    return tuple((side, i) for side, shape in enumerate(shapes) for i in range(height)
                 if _width(shape, i) - _width(shape, i + leg) <= arm)


def _boundary_form(shapes, indices, arm, v):
    """Signed prefix sums of the transposed row vector on the three boundaries."""
    return {(s, i): (1 if s != 2 else -1) *
            sum(v.get((s, j), 0) for j in range(_width(shapes[s], i) - arm))
            for s, i in indices}


def relations(x, arm, leg):
    """A basis for H_T(arm, leg) in the padded row coordinates."""
    if min(arm, leg) < 0:
        raise ValueError("Arm and leg must be nonnegative")

    @cache
    def roots(y):
        return tuple(_roots(y))

    @cache
    def space(y, a, l, height):
        shapes = _shapes(y)
        indices = _eligible(shapes, height, a, l)
        if not y or a >= sum(y[0]) or l >= len(y):
            return tuple({i: 1} for i in indices)
        if l == 0:
            constraints = ({(s, i): d for s, shape in enumerate(_shapes(atom))
                            for i, d in enumerate(shape)}
                           for atom, density in roots(y) if density > a)
            return tuple(_kernel(indices, constraints))
        components = roots(y)
        if a == 0 or components == ((y, 1),):
            dual = _transpose(y)
            constraints = (_boundary_form(shapes, indices, a, v)
                           for v in space(dual, l, a, len(dual)))
            return tuple(_kernel(indices, constraints))

        # Compute just the needed budgets for the earlier components.
        @cache
        def combine(n, budget):
            atom, density = components[n - 1]
            cap = min(budget // density, sum(atom[0]))
            if n == 1:
                return space(atom, cap, l, height)
            return _span(row for b in range(cap + 1)
                         for row in _intersection(combine(n - 1, budget - density * b),
                                                  space(atom, b, l, height)))

        return combine(len(components), a)

    return space(x, arm, leg, len(x))


def effective_states(x, arm, leg):
    """Return the product states in side and row order for one hook class."""
    shapes = _shapes(x)
    eligible = _eligible(shapes, len(x), arm, leg)
    actual = {(s, i) for s, i in eligible
              if _width(shapes[s], i) - _width(shapes[s], i + leg + 1) > arm}
    # Eliminate non-box rows first, then actual rows in reverse order.
    # The free coordinates give the first independent classes modulo H.
    pivots = _echelon(relations(x, arm, leg), key=lambda u: (u in actual, -u[0], -u[1]))
    if set(eligible) - pivots.keys() - actual:
        raise ArithmeticError("Box rows do not span the quotient")
    return {(s, i, shapes[s][i] - arm - 1): "U" if (s, i) in pivots else "L"
            for s, i in sorted(actual)}


def pair(x, arm, leg):
    """Return effective (upper, lower) counts from a rigid LR triangle."""
    values = effective_states(x, arm, leg).values()
    upper = sum(v == "U" for v in values)
    return upper, len(values) - upper


def diagram(x):
    """A physical D_T, keyed by (side, row, column) with output states reversed."""
    classes = {(d - j - 1, sum(t > j for t in shape[i + 1:]))
               for shape in _shapes(x) for i, d in enumerate(shape) for j in range(d)}
    result = {}
    for arm, leg in sorted(classes):
        for box, state in effective_states(x, arm, leg).items():
            result[box] = {"L": "U", "U": "L"}[state] if box[0] == 2 else state
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("arm", type=int)
    parser.add_argument("leg", type=int)
    parser.add_argument("--tableau", action="store_true")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    triangle = _triangle(data) if args.tableau else _from_hive(data)
    print("upper lower")
    print(*pair(triangle, args.arm, args.leg))
