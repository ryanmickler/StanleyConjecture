"""Independent checks for the tableau rule. Run with Sage's Python.

sage -python -B scripts/check_stanley_tableau_hooks.py 8

The LR iterator supplies the test inputs. Only this test file uses Sage.
The reference value uses power sums and exact Gram–Schmidt at q=2, t=3.
"""

from collections import Counter
from functools import cache
from unittest.mock import patch
import sys

from sage.all import Partition, Partitions, QQ, SymmetricFunctions
from sage.libs.lrcalc.lrcalc import lrskew

import stanley_tableau_hooks as hooks


q, t = QQ(2), QQ(3)
symmetric = SymmetricFunctions(QQ)
powers = symmetric.p()
monomials = symmetric.m()


def pairing(v, w):
    return v.scalar_qt(w, q=q, t=t)


@cache
def integral_forms(n):
    """Orthogonalize in increasing lexicographic order, refining dominance."""
    result = {}
    basis = []
    for rho in reversed(list(Partitions(n))):
        v = powers(monomials[rho])
        for w, norm in basis:
            v -= (pairing(v, w) / norm) * w
        basis.append((v, pairing(v, v)))
        for i, j in rho.cells():
            v = v * (1 - q ** rho.arm_length(i, j) * t ** (rho.leg_length(i, j) + 1))
        result[tuple(rho)] = v
    return result


def tableaux(lam):
    """Discard all shapes and contents with more than one possible filling."""
    for d in range(sum(lam) + 1):
        for mu in Partitions(d):
            if not lam.contains(mu):
                continue
            seen = {}
            for tableau in lrskew(lam, mu):
                rows = [[int(i or 0) for i in row] for row in tableau]
                letters = Counter(i for row in rows for i in row if i)
                nu = tuple(letters[i] for i in sorted(letters))
                seen[nu] = rows if nu not in seen else None
            for nu, rows in seen.items():
                if rows is not None:
                    yield tuple(mu), nu, rows


def axes(x):
    """Read the axis counts from atom multiplicities without using the pivots."""
    multiplicity = Counter()
    while x:
        split = hooks._split(x)
        if not split:
            multiplicity[x] += 1
            break
        a, x = split
        multiplicity[a] += 1
    return Counter(i for n in multiplicity.values() for i in range(n))


def check(mu, nu, lam, rows):
    x = hooks._triangle(rows)
    assert hooks._shapes(x) == (mu, nu, tuple(lam))
    tx = hooks._transpose(x)
    assert hooks._transpose(tx) == x
    assert hooks._shapes(tx) == tuple(tuple(Partition(p).conjugate()) for p in (mu, nu, lam))
    counts = hooks.hook_counts(rows)
    assert axes(x) == Counter({a: low for (a, l), (_, low) in counts.items() if l == 0})
    assert axes(tx) == Counter({l: up for (a, l), (up, _) in counts.items() if a == 0})
    original = hooks._join
    atom = hooks._atom

    def reverse(left, right):
        return original(right, left)

    # Start the walk toward a ray from the other free coordinate and
    # exchange 0 and 1 in every interpolation.
    def other_atom(x):
        return atom(x, last=True)

    with patch.object(hooks, "_join", reverse), patch.object(hooks, "_atom", other_atom):
        assert counts == hooks.hook_counts(rows)
    transpose_weights = Counter(hooks._weight(next(iter(v))) for v in hooks._vectors(tx))
    for (a, l), (up, low) in counts.items():
        assert transpose_weights[l + 1, -a] == up
        assert transpose_weights[-l, a + 1] == low

    product = QQ.one()
    for (a, l), (up, low) in counts.items():
        product *= (1 - q ** (a + 1) * t ** l) ** up * (1 - q ** a * t ** (l + 1)) ** low

    def form(shape):
        return integral_forms(sum(shape))[tuple(shape)]

    assert product == pairing(form(mu) * form(nu), form(lam)), (counts, product)


if __name__ == "__main__":
    total = 0
    for n in range(int(sys.argv[1]) + 1):
        for lam in Partitions(n):
            for mu, nu, rows in tableaux(lam):
                try:
                    check(mu, nu, lam, rows)
                except Exception:
                    print("Input", mu, nu, lam, rows, flush=True)
                    raise
                total += 1
        print("Through size", n, "checked", total, flush=True)
