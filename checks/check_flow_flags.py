#!/usr/bin/env python3
"""Exact checks of fixed flags, Pieri chains and their tangent spaces.

Checks the first computation of
notes/inprogress/macdonald_flow_polytope/skew_module_flags.md, §7. For
each history it checks the zero factors of (2), the partition criterion of
Theorem 2 and the module conditions (1). At each accepted history it
compares the tangent character computed from (1), as in §3, with an
independent linearization on the power series lattices. For the fixed
flags of words of full size it checks the splitting J = P + B of the
character of the cotangent bundle and the count of 2 x 2 squares. With
rational evaluation it compares the normalized local terms with (2) and,
for words of full size, the independent frame calculation with (8). It
also confirms the tangent dimensions in the example with two chains of §6.

Range of inputs. All nonempty skew pairs (ν, λ) with |λ| ≤ SIZE and at
most COLUMNS growing columns, with words of zero through min(STEPS, k)
nonempty horizontal steps, where k = |λ| - |ν|. The capacity s is the
larger of the number of steps and the largest overlap of consecutive
columns. Histories of total size larger than k are included as tests of
rejection. The rational comparisons use (q, u) = (2, 3) and
|λ| ≤ EVALUATE. Coefficients are exact. Weights are pairs of exponents of q
and u.

Command, from the repository root, as recorded in the note:

    python3 -B checks/check_flow_flags.py --size 10 --steps 3 --columns 4 --evaluate 8

The defaults are --size 9 --steps 3 --columns 4 --evaluate 6. The script
uses the Python 3 standard library and imports check_flow_tangent_cone.py
from the same directory. On 14 December 2026 the command took 21 seconds.

Expected output of this command. The first line gives ν and λ as column
lengths, the word and the two tangent dimensions in the example of §6.

    Embedded point example (1, 0, 0) (2, 1, 1) (1, 2) [2, 1]
    Histories 1747946

The remaining lines give one count per label, in sorted order of the
labels: A 98064, B 1214118, base 360835, different tangent dimensions
10577, full flags 17364, full with multiple squares 599, full with square
2898, intrinsic comparisons 4242, multiple fixed 14862, ok 74929, one fixed
with tangent 2417, rational comparisons 14261, rigid 10129, shape and word
with a flag 27408, skew 2412. The labels base, B and A count the histories
rejected by the three obstructions tested in tower, and ok counts the
accepted histories.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from math import comb
from fractions import Fraction

from check_flow_tangent_cone import partitions, subshapes, cells, sub, add

ONE = (0, 0)
BETA = (1, 1)


def tangent(times, ell):
    """Linearize the flag equations for multiplication by x and y."""
    parent = {None: None}

    def root(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def var(a, b):
        if a in times and b in times and times[a] < times[b]:
            return (a, b)
        return None

    for a, i in times.items():
        for b, j in times.items():
            if j > i or i == j == ell+1:
                # [x,Z] must preserve the flag and land in the last submodule.
                left = var(a, (b[0]-1, b[1]))
                right = var((a[0]+1, a[1]), b)
                parent[root(left)] = root(right)
            if i <= ell and j >= i:
                below = var(a, (b[0], b[1]-1))
                above = var((a[0], a[1]+1), b)
                parent[root(below)] = root(above)
    free = {}
    for a, b in product(times, repeat=2):
        c = root(var(a, b))
        if c != root(None):
            assert free.setdefault(c, sub(a, b)) == sub(a, b)
    return Counter(free.values())


def times_of(L, V, path):
    """In W, layers from left to right in path are removed from lambda."""
    t = {}
    heights = list(L)
    for r, subset in enumerate(path, 1):
        for j in subset:
            heights[j] -= 1
            t[j, heights[j]] = r
    for j, v in enumerate(V):
        for p in range(v, heights[j]):
            t[j, p] = len(path)+1
    return t


def pieri(V, L, path):
    h = list(L)
    for subset in path:
        for j in subset:
            h[j] -= 1
        if any(a < b for a, b in zip(h, h[1:])):
            return False
    return all(v <= a for v, a in zip(V, h)) and all(
        a <= v for a, v in zip(h[1:], V))


def stable(t, ell):
    """An independent test using the two multiplication matrices."""
    for (i, p), m in t.items():
        right = t.get((i+1, p), 0)
        above = t.get((i, p+1), 0)
        if right > min(m, ell) or (m <= ell and above >= m):
            return False
    return True


def records(active, ell):
    subsets = [tuple(j for j, b in zip(active, bits) if b)
               for bits in product(range(2), repeat=len(active)) if any(bits)]
    return product(subsets, repeat=ell)


def lattice(V, L, path, active):
    """Linearize on the tower over C[[y]] independently of the cell equations.

    At step t, deformation z from k to j changes the diagonal generator
    in column k by y^(a_k + delta) e_j at each subsequent step.
    Rows impose H contained in the last lattice, A killing it, and
    C preserving each intermediate lattice.
    """
    h = [a-b for a, b in zip(L, V)]
    o = [0]+[max(0, b-a) for a, b in zip(V, L[1:])]
    rows, weights = defaultdict(dict), []
    a = [0]*len(L)
    moves = []
    for t, subset in enumerate(path):
        for j in subset:
            for k in active:
                if k not in subset:
                    z = len(moves)
                    delta = a[j]-a[k]
                    moves.append((k, j, delta))
                    weights.append((j-k, L[j]-L[k]-delta))
        for j in subset:
            a[j] += 1
        # C Z - Z C applied to the generators at this step.
        for z, (k, j, delta) in enumerate(moves):
            if o[j]:
                e = a[k]+delta+L[j-1]-L[j]
                if e < a[j-1]:
                    rows[t, k, j-1, e][z] = 1
            if k+1 < len(L) and o[k+1]:
                e = a[k+1]+L[k]-L[k+1]+delta
                if e < a[j]:
                    rows[t, k+1, j, e][z] = -1
    for z, (k, j, delta) in enumerate(moves):
        if h[k]+delta < a[j]:
            rows["B", k, j, h[k]+delta][z] = 1
        if a[k]+delta < o[j]:
            rows["A", k, j, a[k]+delta][z] = 1

    # Sparse exact rank, preserving the torus character in each row.
    pivots = {}
    result = Counter(weights)
    for r in rows.values():
        assert len({weights[i] for i in r}) == 1
        while r:
            i = min(r)
            if i not in pivots:
                pivots[i] = r
                result[weights[i]] -= 1
                break
            p = pivots[i]
            r = {j: c for j in r.keys() | p.keys()
                 if (c := p[i]*r.get(j, 0)-r[i]*p.get(j, 0))}
    return +result


def v_slot(i, j, p, V, L):
    return (1+i-j, 1+V[i]-L[j]+p)


def tower(V, L, path, active, s):
    """Test the three geometric obstructions using numerator characters."""
    a = [0]*len(L)
    base = Counter()
    zeta = 0
    for subset in path:
        zeta += comb(len(subset), 2)
        for j in subset:
            for k in active:
                if k not in subset:
                    w = j-k, a[k]-L[k]-a[j]+L[j]
                    assert w != ONE
                    base[w] += 1
        for j in subset:
            a[j] += 1
    if BETA in base:
        return "base", None
    if any(a[j] > L[j]-V[j] for j in active):
        return "B", None
    if any(j and a[j] < L[j]-V[j-1] for j in active):
        return "A", None
    return "ok", (a, base, zeta)


def euler(c, q, u):
    z = Fraction(1)
    for (i,j), m in c.items():
        z *= (1-q**i*u**j)**m
    return z


def mul_step(q, u, V, L, path, active, s):
    """Independent rational evaluation of the cleared difference path."""
    beta = q*u
    y = {j:q**(-j)*u**(-L[j]) for j in active}
    x = y.copy()
    a = Counter()
    c = Fraction(1)
    for I in path:
        c *= beta**comb(len(I), 2)
        for j in I:
            for k in active:
                if k not in I:
                    c *= (y[k]-beta*y[j])/(y[k]-y[j])
        for j in I:
            y[j] *= u
            a[j] += 1
    for i, j in product(active, repeat=2):
        v = q**(i+1)*u**(V[i]+1)*x[j]
        for p in range(s):
            c *= 1-v*(1/beta if p < a[j] else 1)
            v *= u
    return c


def local(q, u, V, L, path, active, s, data, tan):
    """Critical Koszul terms over the fixed flag divided by the chart factors."""
    a, base, zeta = data
    graph, fibre = Counter(), Counter()
    for i, j in product(active, repeat=2):
        for p in range(s):
            w = v_slot(i, j, p, V, L)
            (fibre if p < a[j] else graph)[w] += 1
    beta = q*u
    dual = Counter({sub(BETA,w):m for w,m in (base+fibre).items()})
    total = graph+dual
    total.subtract(base)
    # The Jacobian quotient of the equation labels retains this character.
    excess = total.copy()
    excess.update(tan)
    assert min(excess.values(), default=0) >= 0
    assert sum(excess.values()) == len(active)**2*s+sum(tan.values())
    det = q**sum(i*m for (i,j),m in (base+fibre).items())
    det *= u**sum(j*m for (i,j),m in (base+fibre).items())
    n, r = len(active), sum(a)
    b = sum(len(I)*(n-len(I)) for I in path)
    assert b == sum(base.values())
    ex = sum(len(I)*sum(map(len,path[t+1:])) for t,I in enumerate(path))
    assert det == (q**n*u**(n-sum(L)+sum(V)))**r*u**ex
    norm = beta**(b+zeta)*det/(-beta)**(b+n*r)
    return norm*euler(total, q, u)

def ratio(a, b):
    """Character of the companion-frame entry from a to b in the dual of W."""
    return sub(b, a)


def springer(V, L, active, t, base, word, sample):
    """Compare the cotangent flag space and the tower, as Laurent characters.

    For a full flag word, T strictly lowers and the base variations go
    in the opposite direction. Independently count the beta summands and
    compare the product with a Macdonald operator path at one rational point.
    """
    n, k = len(active), len(t)
    p, r, z = Counter(), Counter(), Counter()
    u1 = (0, 1)
    for a, b in product(t, repeat=2):
        v = ratio(a, b)
        if a[1]+1 < L[a[0]]:
            p[v] += 1
        if a[1] == V[a[0]]:
            r[add(u1, v)] += 1
        if t[a] > t[b]:
            z[v] += 1
        if t[a] < t[b]:
            z[add(u1, v)] += 1
    assert z == p+base
    assert r == Counter(sub(BETA, v_slot(i, j, level, V, L))
                        for i, j in product(active, repeat=2)
                        for level in range(L[j]-V[j]))
    squares = sum(all((i+x,j+y) in t for x,y in ((0,1),(1,0),(1,1))) for i,j in t)
    assert p[BETA] == squares and not r[ONE] and not base[BETA]
    assert sum(z.values()) == k*k-sum(d*d for d in word)
    if sample:
        q, u = sample
        beta = q*u
        # Remove the vanishing factors from the cotangent directions
        # before evaluating the coefficient of the first possible order.
        other = Counter({sub(BETA,w):m for w,m in z.items() if w != BETA})
        extra = Counter({sub(BETA,w):m for w,m in p.items() if w != BETA})
        leading = euler(other, q, u)*euler(r, q, u)/euler(base, q, u)
        low = Fraction(1)
        for i, j in product(active, repeat=2):
            for level in range(L[j]-V[j]):
                a,b = v_slot(i, j, level, V, L)
                low *= q**a*u**b
        g = sum(z.values())//2
        D = q**n*u**(n-k)
        gamma = (-1)**(k*(n-1))*D**k*beta**comb(k,2)/low
        v = gamma*q**(-g)*leading/(euler(extra, q, u)*euler(r, q, u))
        left = Fraction(1)
        cur = {j:q**(-j)*u**(-L[j]) for j in active}
        for a, d in enumerate(word, 1):
            I = {j for (j,r0),m in t.items() if m==a}
            assert d==len(I)
            left *= beta**comb(d, 2)
            for j in I:
                for k0 in active:
                    if k0 not in I:
                        left *= (cur[k0]-beta*cur[j])/(cur[k0]-cur[j])
            for j in I:
                cur[j] *= u
        assert v == left
    return squares


def check(size, steps, columns, evaluate):
    totals = Counter()
    for N in range(1, size+1):
        for L in partitions(N, N):
            for V in subshapes(L, N):
                active = tuple(i for i, (v,l) in enumerate(zip(V,L)) if v < l)
                if not 0 < len(active) <= columns:
                    continue
                overlap = max([0]+[b-a for a, b in zip(V, L[1:])])
                totals['skew'] += 1
                for ell in range(min(steps, N-sum(V))+1):
                    s = max(overlap, ell)
                    words = defaultdict(list)
                    for path in records(active, ell):
                        cause, data = tower(V, L, path, active, s)
                        totals[cause] += 1
                        ok = data is not None
                        assert ok == pieri(V, L, path), (V, L, path)
                        t = times_of(L, V, path)
                        assert ok == (len(t)==N-sum(V) and stable(t, ell)), (V, L, path)
                        if not ok:
                            continue
                        tan = tangent(t, ell)
                        assert tan == lattice(V, L, path, active), (V,L,path,tan)
                        word = tuple(map(len, path))
                        words[word].append(sum(tan.values()))
                        if sum(word)==N-sum(V):
                            totals['full flags'] += 1
                            sample = (Fraction(2), Fraction(3)) if N <= evaluate else None
                            squares = springer(V, L, active, t, data[1], word, sample)
                            totals['full with square'] += bool(squares)
                            totals['full with multiple squares'] += (squares > 1)
                            totals['intrinsic comparisons'] += bool(sample)
                        if evaluate and N <= evaluate:
                            q, u = Fraction(2), Fraction(3)
                            a = local(q, u, V, L, path, active, s, data, tan)
                            assert a and a == mul_step(q, u, V, L, path, active, s)
                            totals['rational comparisons'] += 1
                    for word, dims in words.items():
                        totals['shape and word with a flag'] += 1
                        if len(dims) > 1:
                            totals['multiple fixed'] += 1
                        if not any(dims):
                            totals['rigid'] += 1
                        if len(dims)==1 and dims[0]:
                            totals['one fixed with tangent'] += 1
                        if len(set(dims))>1:
                            totals['different tangent dimensions'] += 1
                        if V==(1,0,0) and L==(2,1,1) and word==(1,2):
                            assert sorted(dims)==[1,2]
                            print("Embedded point example", V, L, word, dims)
    print("Histories", sum(totals[k] for k in ("ok", "A", "B", "base")))
    for key in sorted(totals):
        print(key, totals[key])


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--size", type=int, default=9)
    p.add_argument("--steps", type=int, default=3)
    p.add_argument("--columns", type=int, default=4)
    p.add_argument("--evaluate", type=int, default=6)
    args = p.parse_args()
    check(args.size, args.steps, args.columns, args.evaluate)
