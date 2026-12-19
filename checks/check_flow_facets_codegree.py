"""Exact checks of the facet count and the codegree of the flow polytope P_{n,R,s}.

Checks notes/flow_polytope/facets_and_codegree.md against the Lean modules
StanleyConj/MacdonaldFlowFacets.lean and StanleyConj/MacdonaldFlowCodegree.lean.
The polytope is the flow polytope of StanleyConj/MacdonaldFlowPolytope.lean, given
by the cut description of MacdonaldFlow.mem_polytope_iff_cuts: x >= 0 on the forward
edges, x <= 1 on the n*n*s direct edges, conservation at the R intermediate
vertices, and for every set A of sinks and B of sources other than (empty, empty)
and (all, all) the cut inequality

    sum_{i in A} r_i(x) - sum_{j in B} c_j(x) <= s * |A| * (n - |B|).

Each pair k < l of intermediate vertices has two internal edges ('A' and 'B'),
as in MacdonaldFlow.Internal.

facets n R s
    Removes redundant inequalities one at a time by exact linear programming
    (PPL backend): an inequality is dropped when maximizing its left side over
    the remaining system, with the inequality relaxed by 1, gives at most its
    right side. It prints the number of remaining inequalities by kind and the
    formula 2nR + R(R-1) + 2n^2 s + (2^n - 2)^2 + 2n, and whether the cut
    inequalities that remain are exactly those of the admissible pairs
    (MacdonaldFlow.AdmissibleCut).

codeg n R s
    Finds the least k for which the integer program with x_e >= 1 on every
    forward edge, x_d <= k - 1 on every direct edge, conservation, and every
    nontrivial cut inequality of k*P_{n,R,s} tightened by 1 is feasible. It
    prints this k and the formula 1 + ceil((m + 1)/(s n)) with
    m = R + ceil(floor(R^2/2)/n). This is MacdonaldFlow.IsStrictInteriorPoint.

Command, from the repository root (needs Sage):

    sage -python checks/check_flow_facets_codegree.py both n R s

Cases run and outcomes (18 December 2026, SageMath 10.9 with the PPL backend). Every
computed value equals the formula, and in every facets case the cut inequalities
that remain are exactly those of the admissible pairs.

    facets: (n, R, s)  facets  nonneg  cap  cut
            (2, 1, 1)    20       8     4    8
            (2, 2, 1)    26      14     4    8
            (2, 1, 2)    28      12     8    8
            (2, 2, 2)    34      18     8    8
            (3, 1, 1)    66      15     9   42
            (3, 2, 1)    74      23     9   42
            (3, 1, 2)    84      24    18   42
            (2, 3, 1)    34      22     4    8
            (4, 1, 1)   244      24    16  204
            (3, 3, 1)    84      33     9   42
            (4, 2, 1)   254      34    16  204

    codeg:  (1,1,3) 2   (1,3,1) 9   (1,3,2) 5   (1,4,1) 14  (1,4,3) 6
            (2,1,3) 2   (2,3,1) 4   (2,3,2) 3   (2,4,1) 6   (2,4,2) 4
            (2,5,1) 7   (3,2,1) 3   (3,3,1) 3   (3,4,1) 4   (3,5,1) 5
            (3,2,2) 2   (3,1,2) 2   (4,1,1) 2   (4,2,1) 2   (4,3,1) 3
            (4,5,1) 4   (4,6,1) 4   (5,4,1) 3   (5,6,1) 4   (3,6,1) 6
            (2,6,1) 9   (2,6,2) 5   (1,5,2) 10

The facet counts reproduce those recorded by Copilot in
notes/inprogress/macdonald_flow_polytope/ehrhart_conjectures.md on the branch
copilot/flow-polytope-ehrhart (commit 07f28f4). The Lean results prove both formulas
for all n, R, s >= 1 (n >= 2 for the facets); this script is an independent check.
"""
import sys
from math import ceil
from sage.all import MixedIntegerLinearProgram, QQ

def network(n, R, s):
    pairs = [(k, l) for k in range(R) for l in range(k+1, R)]
    E = []  # (kind, data)
    for j in range(n):
        for k in range(R): E.append(('x', j, k))
    for k in range(R):
        for i in range(n): E.append(('y', k, i))
    for (k, l) in pairs:
        E.append(('A', k, l)); E.append(('B', k, l))
    for j in range(n):
        for i in range(n):
            for a in range(s): E.append(('d', j, i, a))
    idx = {e: t for t, e in enumerate(E)}
    N = len(E)
    eqs = []
    for k in range(R):
        row = [0]*N
        for j in range(n): row[idx[('x', j, k)]] += 1
        for i in range(n): row[idx[('y', k, i)]] -= 1
        for (a, b) in pairs:
            for t in 'AB':
                if b == k: row[idx[(t, a, b)]] += 1
                if a == k: row[idx[(t, a, b)]] -= 1
        eqs.append(row)
    # inequalities as (row, rhs, label): row . x <= rhs  (rhs given as function of dilation k: rhs*k)
    ineqs = []
    for t in range(N):
        row = [0]*N; row[t] = -1
        ineqs.append((row, 0, ('nonneg', E[t])))
    for t, e in enumerate(E):
        if e[0] == 'd':
            row = [0]*N; row[t] = 1
            ineqs.append((row, 1, ('cap', e)))
    for Im in range(1 << n):
        I = [i for i in range(n) if Im >> i & 1]
        for Jm in range(1 << n):
            J = [j for j in range(n) if Jm >> j & 1]
            if (Im == 0 and Jm == 0) or (len(I) == n and len(J) == n):
                continue
            row = [0]*N
            for i in I:
                for k in range(R): row[idx[('y', k, i)]] += 1
                for j in range(n):
                    for a in range(s): row[idx[('d', j, i, a)]] += 1
            for j in J:
                for k in range(R): row[idx[('x', j, k)]] -= 1
                for i in range(n):
                    for a in range(s): row[idx[('d', j, i, a)]] -= 1
            ineqs.append((row, s*len(I)*(n-len(J)), ('cut', tuple(I), tuple(J))))
    return E, eqs, ineqs

def count_facets(n, R, s):
    E, eqs, ineqs = network(n, R, s)
    N = len(E)
    active = list(range(len(ineqs)))
    for t in range(len(ineqs)):
        others = [u for u in active if u != t]
        p = MixedIntegerLinearProgram(maximization=True, solver='PPL')
        x = p.new_variable(real=True)
        for row in eqs:
            p.add_constraint(p.sum(row[c]*x[c] for c in range(N) if row[c]) == 0)
        for u in others:
            row, rhs, _ = ineqs[u]
            p.add_constraint(p.sum(row[c]*x[c] for c in range(N) if row[c]) <= rhs)
        row, rhs, _ = ineqs[t]
        obj = p.sum(row[c]*x[c] for c in range(N) if row[c])
        p.add_constraint(obj <= rhs + 1)
        p.set_objective(obj)
        val = p.solve()
        if val <= rhs:
            active.remove(t)
    kinds = {}
    for u in active:
        kinds[ineqs[u][2][0]] = kinds.get(ineqs[u][2][0], 0) + 1
    return len(active), kinds, [ineqs[u][2] for u in active if ineqs[u][2][0] == 'cut']

def interior_feasible(n, R, s, k):
    E, eqs, ineqs = network(n, R, s)
    N = len(E)
    p = MixedIntegerLinearProgram(maximization=False)
    x = p.new_variable(integer=True)
    for row in eqs:
        p.add_constraint(p.sum(row[c]*x[c] for c in range(N) if row[c]) == 0)
    for row, rhs, _ in ineqs:
        p.add_constraint(p.sum(row[c]*x[c] for c in range(N) if row[c]) <= k*rhs - 1)
    p.set_objective(p.sum(x[c] for c in range(N)))
    try:
        p.solve(); return True
    except Exception:
        return False

def codeg(n, R, s):
    k = 1
    while not interior_feasible(n, R, s, k):
        k += 1
    return k

def facet_formula(n, R, s):
    return 2*n*R + R*(R-1) + 2*n*n*s + (2**n - 2)**2 + 2*n

def admissible_cuts(n):
    """The admissible pairs of MacdonaldFlow.AdmissibleCut, as (sinks, sources)."""
    out = set()
    for Im in range(1 << n):
        I = tuple(i for i in range(n) if Im >> i & 1)
        for Jm in range(1 << n):
            J = tuple(j for j in range(n) if Jm >> j & 1)
            if ((len(I) == 1 and len(J) == 0) or (len(I) == n and len(J) == n - 1)
                    or (0 < len(I) < n and 0 < len(J) < n)):
                out.add((I, J))
    return out

def codeg_formula(n, R, s):
    m = R + ceil((R*R//2) / n)
    return 1 + ceil((m + 1) / (s*n))

if __name__ == '__main__':
    mode = sys.argv[1]; n, R, s = map(int, sys.argv[2:5])
    if mode in ('facets', 'both'):
        f, kinds, cuts = count_facets(n, R, s)
        print((n, R, s), 'facets', f, kinds, 'formula', facet_formula(n, R, s), flush=True)
        kept = {(c[1], c[2]) for c in cuts}
        print((n, R, s), 'kept cuts are the admissible pairs:', kept == admissible_cuts(n),
              flush=True)
    if mode in ('codeg', 'both'):
        print((n, R, s), 'codeg', codeg(n, R, s), 'formula', codeg_formula(n, R, s), flush=True)
