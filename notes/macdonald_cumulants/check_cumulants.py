"""Check Dołęga's Conjecture 1.2 (arXiv:1707.02656v2, p. 4) in small cases.

For every multiset of at least two nonempty partitions of total size at most
MAX_SIZE this computes the Schur coefficients of

    (q-1)^(1-r) * sum over set partitions pi of
        (-1)^(|pi|-1) (|pi|-1)! * product over blocks B of H[lambda^B]

exactly, with H the modified Macdonald functions of Sage and lambda^B the
rowwise sum. It checks that each is a polynomial in q and t with nonnegative
integer coefficients, and it prints the three examples of the note
notes/macdonald_cumulants/schur_positivity.md.

    sage -python -B notes/macdonald_cumulants/check_cumulants.py [MAX_SIZE]
"""
import sys
from itertools import combinations_with_replacement
from sage.all import (FractionField, Partition, Partitions, PolynomialRing, QQ,
                      SetPartitions, SymmetricFunctions, factorial, prod)

MAX_SIZE = int(sys.argv[1]) if len(sys.argv) > 1 else 5
R = PolynomialRing(QQ, "q,t")
q, t = R.gens()
Sym = SymmetricFunctions(FractionField(R))
s, H = Sym.s(), Sym.macdonald(q=q, t=t).Ht()
cache = {}


def modified(lam):
    if lam not in cache:
        cache[lam] = s(H[lam])
    return cache[lam]


def rowwise_sum(shapes):
    height = max(len(lam) for lam in shapes)
    return Partition([sum(lam[k] if k < len(lam) else 0 for lam in shapes)
                      for k in range(height)])


def cumulant(shapes):
    r = len(shapes)
    total = s.zero()
    for pi in SetPartitions(range(r)):
        k = len(pi)
        term = prod((modified(rowwise_sum([shapes[i] for i in B])) for B in pi), s.one())
        total += (-1) ** (k - 1) * factorial(k - 1) * term
    return total / (q - 1) ** (r - 1)


def check(shapes):
    count = 0
    for mu, c in cumulant(shapes):
        assert c.denominator().is_unit(), (shapes, mu, c)
        p = R(c)
        assert all(a in QQ and a >= 0 and a.denominator() == 1
                   for a in p.coefficients()), (shapes, mu, p)
        count += 1
    return count


box, column = Partition([1]), Partition([1, 1])
assert cumulant([box, box]) == s[1, 1]
assert cumulant([column, box]) == s[2, 1] + t * s[1, 1, 1]
assert cumulant([box, box, box]) == s[2, 1] + (q + 2) * s[1, 1, 1]

shapes = [lam for n in range(1, MAX_SIZE) for lam in Partitions(n)]
tuples = coefficients = 0
for r in range(2, MAX_SIZE + 1):
    for family in combinations_with_replacement(shapes, r):
        if sum(lam.size() for lam in family) <= MAX_SIZE:
            tuples += 1
            coefficients += check(list(family))
print(f"total size at most {MAX_SIZE}: {tuples} families of at least two partitions, "
      f"{coefficients} nonzero Schur coefficients, all in N[q,t]")
