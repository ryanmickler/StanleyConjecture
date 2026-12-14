#!/usr/bin/env python3
"""Exact check of the pairing formula (9) of the flag calculation.

Checks (9) of notes/inprogress/macdonald_flow_polytope/skew_module_flags.md,
as the second computation of §7 of that note.

Statement. For each triple T = (μ, ν; λ) with μ nonempty, ν ⊆ λ and
|λ| = |μ| + |ν|, including ν empty, the integral Macdonald pairing
⟨J_μ J_ν, J_λ⟩ equals the value of (9). On one side the script forms the
integral Macdonald polynomials by orthogonalizing elementary products in
the power-sum scalar product, multiplies and pairs. On the other it uses
the independently orthogonalized first input at exchanged parameters,
enumerates the fixed flags, evaluates the leading coefficient by (7) and
(10), and restores all factors of (9). This tests the Euler characteristic
formula and the normalization. It does not compute the homology groups of
(5).

Range of inputs. All such triples with |λ| ≤ SIZE, at the two parameter
points (q, t) = (2, 1/3) and (2/5, 3/4), in exact rational arithmetic.

Command, from the repository root:

    python3 -B checks/check_flow_flag_pairing.py --size 9

The default SIZE is 7. The script uses the Python 3 standard library and
imports check_flow_flags.py and check_flow_tangent_cone.py from the same
directory. On 14 December 2026 the command took 21 seconds.

Expected output of this command, one line for each parameter point:

    Size through 9 at 2 1/3 {'triples': 9284, 'nonzero': 2623, 'with squares': 2573, 'nonzero with squares': 272, 'multiple squares': 1085}
    Size through 9 at 2/5 3/4 {'triples': 9284, 'nonzero': 2623, 'with squares': 2573, 'nonzero with squares': 272, 'multiple squares': 1085}
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

from check_flow_flags import ONE, BETA, ratio, euler, v_slot
from check_flow_tangent_cone import cells, partitions, subshapes, add, sub


@cache
def shapes(n):
    return tuple(sorted(partitions(n, n)))


def transpose(rows):
    return tuple(sum(r > j for r in rows) for j in range(max(rows, default=0)))


def times(a, b):
    c = Counter()
    for p, u in a.items():
        for r, v in b.items():
            c[tuple(sorted(p+r, reverse=True))] += u*v
    return dict(c)


def z(p):
    return prod(i**m*factorial(m) for i,m in Counter(p).items())


@cache
def elementary(d):
    return {p: Fraction((-1)**(d-len(p)), z(p)) for p in shapes(d)}


@cache
def norm(p, q, t):
    return z(p)*prod((1-q**d)/(1-t**d) for d in p)


def inner(f, g, q, t):
    return sum(a*g.get(p, 0)*norm(p,q,t) for p,a in f.items())


def integral_factor(rows, q, t):
    c = transpose(rows)
    return prod(1-q**(r-1-j)*t**(c[j]-i) for i,r in enumerate(rows) for j in range(r))


@cache
def macdonald_basis(n, q, t):
    """Integral J in power sums and elementary products, keyed by row shape."""
    basis = {}
    for row in shapes(n):
        # e_transpose(row) is monic with the same leading monomial as P_row.
        col = transpose(row)
        f = {(): Fraction(1)}
        for d in col:
            f = times(f, elementary(d))
        e = {col: Fraction(1)}
        for g, h, gg in basis.values():
            b = inner(f,g,q,t)/gg
            if b:
                for x, poly in [(f,g),(e,h)]:
                    for index, a in poly.items():
                        x[index] = x.get(index,0)-b*a
        a = integral_factor(row, q, t)
        f = {j:a*v for j,v in f.items() if v}
        e = {j:a*v for j,v in e.items() if v}
        basis[row] = f,e,inner(f,f,q,t)
    return basis


def endpoints(V, L, active, q, t):
    """Reversed hooks B and pair interactions A, in physical columns."""
    B = Fraction(1)
    for j, shape in enumerate((V,L)):
        for i,p in cells(shape):
            a, l = sum(b>p for b in shape[i+1:]), shape[i]-1-p
            upper = (i in active) == (j==0)
            B *= q**(a+upper)*t**(l+(not upper))-1
    beta = q/t

    def F(j, h):
        w = Fraction(1)
        for p in range(1,h+1):
            r = q**j*t**p
            w *= (1-beta*r)/((1-r)*beta)
        return w

    A = prod(beta**(L[i]-V[i])*F(j-i,L[i]-L[j])/F(j-i,V[i]-V[j])
             for i,j in combinations(active,2))
    return B/A


def fixed_flags(V, L, word):
    """Recursively remove actual horizontal strips from the physical shape."""
    if not word:
        if V == L:
            yield {}
        return
    for cut in combinations([j for j in range(len(L)) if L[j]>V[j]],word[0]):
        H = tuple(n-(j in cut) for j,n in enumerate(L))
        if any(a<b for a,b in zip(H,H[1:])):
            continue
        for tail in fixed_flags(V,H,word[1:]):
            yield {**{c:t+1 for c,t in tail.items()}, **{(j,H[j]):1 for j in cut}}


def complement(space):
    return Counter({sub(BETA,w): m for w,m in space.items()})


def flag_pairing(V, L, q, t):
    """All first inputs by (9) of skew_module_flags.md. The leading homological
    coefficient comes from (7), and ordinary fixed-point localization on the
    companion chart gives the local terms (10). No shift operator or Pieri
    coefficient occurs in this calculation.
    """
    active = [i for i in range(len(L)) if V[i]<L[i]]
    n, k = len(active), sum(L)-sum(V)
    u = 1/t
    W = cells(L)-cells(V)
    frame = Counter(ratio(a,b) for a,b in product(W,repeat=2) if a[1]+1<L[a[0]])
    R = Counter(add((0,1),ratio(a,b)) for a,b in product(W, repeat=2) if a[1]==V[a[0]])
    c = sum(max(0, L[j]-V[j-1]-1) for j in range(1,len(L)))
    U = complement(frame)
    assert U.pop(ONE,0) == c
    low = Fraction(1)
    for i,j in product(active, repeat=2):
        for p in range(L[j]-V[j]):
            a,b = v_slot(i, j, p, V, L)
            low *= q**a*u**b
    gamma = (-1)**(k*(n-1))*(q**n*u**(n-k))**k*(q*u)**comb(k,2)/low
    common = endpoints(V,L,active,q,t)*gamma/(euler(R,q,u)*euler(U,q,u))
    words = {}
    for d in shapes(k):
        if max(d)>n:
            continue
        g = comb(k,2)-sum(comb(a,2) for a in d)
        lead = 0
        for H in fixed_flags(V,L,d):
            tangent = Counter()
            for a,b in product(W,repeat=2):
                if H[a]>H[b]:
                    tangent[ratio(a,b)] += 1
                elif H[a]<H[b]:
                    tangent[add((0,1),ratio(a,b))] += 1
            assert frame <= tangent
            cotangent = complement(tangent)
            assert cotangent.pop(ONE,0)==c
            lead += euler(R,q,u)*euler(cotangent,q,u)/euler(tangent-frame,q,u)
        words[d] = q**(-g)*lead
    dual = macdonald_basis(k,t,q)
    return {mu:common*(-1)**k*sum(words.get(d,0)*v
                for d,v in dual[transpose(mu)][1].items()) for mu in shapes(k)}, c


def run(N,q,t):
    counts = Counter()
    for size in range(1,N+1):
        for lam in shapes(size):
            L = transpose(lam)
            output = macdonald_basis(size,q,t)[lam][0]
            for V in subshapes(L,size):
                if V==L:
                    continue
                first = macdonald_basis(size-sum(V),q,t)
                second = macdonald_basis(sum(V),q,t)[transpose(V)][0]
                actual,c = flag_pairing(V,L,q,t)
                for mu,n in actual.items():
                    target = inner(times(first[mu][0],second),output,q,t)
                    assert target==n, (q,t,mu,V,L,n,target)
                    counts['triples'] += 1
                    counts['nonzero'] += bool(target)
                    counts['with squares'] += c>0
                    counts['nonzero with squares'] += bool(target) and c>0
                    counts['multiple squares'] += c>1
    print("Size through",N,"at",q,t, dict(counts),flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size",type=int,default=7)
    args = parser.parse_args()
    for q,t in [(2,Fraction(1,3)),(Fraction(2,5),Fraction(3,4))]:
        run(args.size, Fraction(q), Fraction(t))
