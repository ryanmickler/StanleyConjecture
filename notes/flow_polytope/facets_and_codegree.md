# Facets and codegree of the flow polytope

This note proves two results about the flow polytope $`𝒫_{n,R,s}`$ of
[the guide](../../HIGHLIGHTS.md#the-flow-polytope-of-a-triple): an irredundant description
by $`2nR+R(R-1)+2n^2s+(2^n-2)^2+2n`$ inequalities, and the least dilate with an integer
point strictly inside every inequality. Both results and their proofs are ours, found on
18 December 2026 from the facet counts and codegrees recorded in
`notes/inprogress/macdonald_flow_polytope/ehrhart_conjectures.md` on the branch
`copilot/flow-polytope-ehrhart` (commit `07f28f4`).

**Status.** Lean proofs with no admitted results and no explicit hypotheses, in
[`MacdonaldFlowFacets.lean`](../../StanleyConj/MacdonaldFlowFacets.lean),
[`MacdonaldFlowCodegree.lean`](../../StanleyConj/MacdonaldFlowCodegree.lean) and the shared
module [`MacdonaldFlowStrictCuts.lean`](../../StanleyConj/MacdonaldFlowStrictCuts.lean).
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every main
theorem. Two deductions are not formalized: from the facts proved in §1 to the statement
that the faces are facets and that there are no others, and the comparison of the strict
interior points of §2 with the relative interior (`intrinsicInterior`). The exact
computations of
[`check_flow_facets_codegree.py`](../../checks/check_flow_facets_codegree.py) agree with
both formulas (§3).

## Setting

The network has n sources, n sinks and R intermediate vertices in a fixed order. Its forward
edges are the boundary edges (each source to each intermediate vertex and each intermediate
vertex to each sink), two internal edges from each intermediate vertex to each later one,
and s direct edges from each source to each sink. There are

```math
N=2nR+R(R-1)+n^2s
```

forward edges. For a real vector x on the forward edges write $`r_i(x)`$ for the total
entering sink i and $`c_j(x)`$ for the total leaving source j. The vector x is
**conserved** (`MacdonaldFlow.Conserved`) if its inflow equals its outflow at every
intermediate vertex. The **cut value** of x at a set A of sinks and a set B of sources is

```math
\mathrm{cut}_{A,B}(x):=\sum_{i\in A}r_i(x)-\sum_{j\in B}c_j(x)
```

(`MacdonaldFlow.cutValue`). By `MacdonaldFlow.mem_polytope_iff_cuts`, x lies in
$`𝒫_{n,R,s}`$ exactly when x ≥ 0, x ≤ 1 on every direct edge, x is conserved, and
$`\mathrm{cut}_{A,B}(x)\le s\lvert A\rvert(n-\lvert B\rvert)`$ for every A and B.

## 1. The facets

A pair (A, B) is **admissible** (`MacdonaldFlow.AdmissibleCut`) if one of the following
holds.

* |A| = 1 and B = ∅.
* A is the set of all sinks and |B| = n − 1.
* A and B are both nonempty and proper.

For n ≥ 2 the three classes are disjoint and there are $`(2^n-2)^2+2n`$ admissible pairs
(`MacdonaldFlow.card_admissiblePair`). Let 𝓛 (`MacdonaldFlow.FacetIneq`) be the family of
inequalities

* $`x_e\ge 0`$ for every forward edge e;
* $`x_d\le 1`$ for every direct edge d;
* $`\mathrm{cut}_{A,B}(x)\le s\lvert A\rvert(n-\lvert B\rvert)`$ for every admissible
  pair (A, B).

`MacdonaldFlow.FacetIneq.lhs` and `MacdonaldFlow.FacetIneq.rhs` write each inequality ι as
$`\mathrm{lhs}_ι(x)\le\mathrm{rhs}_ι`$ with a linear left side.

**Theorem 1.** The following hold.

1. For all n, R and s, a real forward vector lies in $`𝒫_{n,R,s}`$ if and only if it is
   conserved and satisfies every inequality of 𝓛 (`MacdonaldFlow.mem_polytope_iff_facetIneq`).
2. Let n ≥ 2, R ≥ 1 and s ≥ 1. Every inequality ι of 𝓛 is an equality at some point of
   $`𝒫_{n,R,s}`$ at which every other inequality of 𝓛 is strict
   (`MacdonaldFlow.exists_facet_witness`).
3. Under the same hypotheses, for every ι there is a conserved vector that violates ι and
   satisfies every other inequality of 𝓛 (`MacdonaldFlow.exists_violating`). So no
   inequality of 𝓛 can be omitted.
4. Under the same hypotheses, the faces $`\{x\in𝒫_{n,R,s}:\mathrm{lhs}_ι(x)=\mathrm{rhs}_ι\}`$
   for ι ∈ 𝓛 are pairwise distinct (`MacdonaldFlow.face_injective`), and there are
   $`2nR+R(R-1)+2n^2s+(2^n-2)^2+2n`$ of them (`MacdonaldFlow.ncard_faces`,
   `MacdonaldFlow.card_facetIneq`).
5. For n, R, s ≥ 1 the polytope has a point at which every inequality of 𝓛 is strict
   (`MacdonaldFlow.exists_mem_polytope_forall_lt`).

By 1 and 5, $`𝒫_{n,R,s}`$ is full-dimensional in the space of conserved vectors. By 2, the
face of each inequality of 𝓛 contains a point at which all the other inequalities are
strict, so it has dimension one less than the polytope, and by 1 every facet is the face of
some inequality of 𝓛. Hence $`𝒫_{n,R,s}`$ has exactly
$`2nR+R(R-1)+2n^2s+(2^n-2)^2+2n`$ facets for n ≥ 2 and R, s ≥ 1. This last deduction uses
the dimension theory of polyhedra and is not formalized; Lean proves 1 to 5.

The count splits as N nonnegativity inequalities, $`n^2s`$ capacity inequalities and
$`(2^n-2)^2+2n`$ cut inequalities. For n = 1 the cut ({1}, ∅) is in both of the first two
classes, the count is different, and the theorem is not claimed.

### Proof of 1

The forward direction is `MacdonaldFlow.mem_polytope_iff_cuts`. For the converse, the
admissible cut ({i}, ∅) gives $`r_i\le sn`$. The admissible cut (all sinks, all sources but
j) gives $`c_j\le sn`$, since conservation makes $`\sum_ir_i=\sum_jc_j`$
(`MacdonaldFlow.sum_margins`). With $`r,c\ge 0`$ these bounds give every cut that is not
admissible.

* If A = ∅ the cut value is $`-\sum_{j\in B}c_j\le 0`$.
* If B is the set of all sources the cut value is $`\sum_{i\in A}r_i-\sum_ir_i\le 0`$.
* If B = ∅ the cut value is at most $`sn\,\lvert A\rvert`$.
* If A is the set of all sinks the cut value is $`\sum_{j\notin B}c_j\le sn\,(n-\lvert B\rvert)`$.

In every other case A and B are nonempty and proper, so (A, B) is admissible.

### Proof of 2

Each witness is built from the positive conserved vector `MacdonaldFlow.baseFlow`. Put
$`A_0:=R(R-1)+1`$ and let $`d^+(t)`$ and $`d^-(t)`$ be the numbers of internal edges leaving
and entering the intermediate vertex t. The base flow is $`A_0+d^+(t)/n`$ on each edge from a
source to t, $`A_0+d^-(t)/n`$ on each edge from t to a sink, 1 on every internal edge and 1/2
on every direct edge. At t both the inflow and the outflow equal $`nA_0+d^+(t)+d^-(t)`$. Every
value is positive and below $`2A_0`$, and the boundary values are at least $`A_0`$. Let M be
the total of the base flow and $`\delta:=1/(4(M+1))`$ (`MacdonaldFlow.witnessScale`), so
that δ times any margin of the base flow is below 1/4.

Strict cuts come from tables. If the margins r and c of a vector are the row and column sums
of an n × n table y, then

```math
\mathrm{cut}_{A,B}=\sum_{i\in A,\,j\notin B}y_{ij}-\sum_{i\notin A,\,j\in B}y_{ij}
```

(`MacdonaldFlow.Table.sum_row_sub_sum_col`). If every entry lies in [0, s], the cut
inequality of (A, B) is strict as soon as some entry in A × Bᶜ is below s or some entry in
Aᶜ × B is positive (`MacdonaldFlow.Table.cut_lt_of_exists`). An admissible pair is neither
(∅, ∅) nor (all sinks, all sources), so a table with every entry strictly between 0 and s
makes every admissible cut strict.

**Nonnegativity of e** (`MacdonaldFlow.exists_witness_nonneg`). The detour of e
(`MacdonaldFlow.detour`) is 1 on e, plus 1/n on each edge from a source into the start of e
if e starts at an intermediate vertex, plus 1/n on each edge from the end of e to a sink if e
ends at an intermediate vertex. It is conserved. The witness is
$`\delta\,(b-b_e\,\mathrm{detour}(e))`$, where b is the base flow. It vanishes on e. On any
other edge e′ the subtracted amount is at most $`b_e/n<2A_0/n\le A_0`$ when e′ is a boundary
edge and zero otherwise, so the witness is
positive there (`MacdonaldFlow.detour_bound`, which uses n ≥ 2). Its total is below 1/4, so
every capacity inequality is strict and every margin is below 1 ≤ s. Every sink has two
distinct incoming edges, from the first intermediate vertex and from the first source at
level 0, so every margin is positive. The rank-one table $`r_ic_j/\sum_jc_j`$ then has every
entry strictly between 0 and s (`MacdonaldFlow.lhs_lt_of_pos`).

**Capacity of the direct edge d** (`MacdonaldFlow.exists_witness_cap`). Start from
$`\delta\,b+(1-\delta/2)\,𝟙_d`$, where $`𝟙_d`$ is the indicator of d. This is 1 on d and
δ/2 on every other direct edge, and its margins are below 1/4 + 1 ≤ 3n/4. Add flow routed through the first intermediate vertex
(`MacdonaldFlow.route`, `MacdonaldFlow.exists_route`) to make every margin 3n/4. The routed
flow is nonnegative and zero on the direct edges. The constant table 3/4 has these margins,
and 3/4 < s.

**Cut of an admissible pair (A, B)** (`MacdonaldFlow.exists_witness_cut`). Let y be the table
`MacdonaldFlow.cutTable` that is s on A × Bᶜ, 0 on Aᶜ × B and s/2 elsewhere. Every row and
column sum of y is at least s/2, because A is nonempty and B is proper. Route flow through
the first intermediate vertex so that δ·b plus the routed flow has margins the row and column
sums of y. The cut of (A, B) is then $`s\,\lvert A\rvert\,(n-\lvert B\rvert)`$, an equality
(`MacdonaldFlow.cut_cutTable`). For another admissible pair (A′, B′), the cut is strict unless
y = s on all of A′ × B′ᶜ and y = 0 on all of A′ᶜ × B′. That means every i ∈ A′ and j ∉ B′
satisfy i ∈ A and j ∉ B, and every i ∉ A′ and j ∈ B′ satisfy i ∉ A and j ∈ B.
`MacdonaldFlow.AdmissibleCut.eq_of_forall` shows that for n ≥ 2 these conditions force
(A′, B′) = (A, B). If A′ and B′ are nonempty and proper, the conditions give A′ ⊆ A ⊆ A′ and
B ⊆ B′ ⊆ B. If |A′| = 1 and B′ = ∅, they give B = ∅ and A′ ⊆ A, and among admissible pairs
with B = ∅ only |A| = 1 remains when n ≥ 2. If A′ is the set of all sinks and |B′| = n − 1,
they give that A is the set of all sinks and B ⊆ B′, and then |B| = n − 1 forces B = B′.

In all three witnesses every forward edge is positive and every direct edge other than a
tight one is below 1, so the remaining inequalities of 𝓛 are strict.

### Proof of 3, 4 and 5

For 3, move the witness of ι a small distance along a conserved direction v that increases
the left side of ι: minus the detour of e for a nonnegativity inequality, the indicator of d
for a capacity inequality, and the indicator of a direct edge from a source j ∉ B to a sink
i ∈ A for a cut inequality. The left sides are linear
(`MacdonaldFlow.FacetIneq.lhs_add_smul`) and the other inequalities are strict at the
witness, so for small ε > 0 they stay strict. For 4, the witness of ι lies on the face of ι
and on no other face. For 5, δ·b is positive with total below 1/4, and
`MacdonaldFlow.lhs_lt_of_pos` applies.

### The count

There are nR + Rn boundary edges, R(R − 1) internal edges (`MacdonaldFlow.card_internal`) and
$`n^2s`$ direct edges, each with one nonnegativity inequality, and the direct edges have
$`n^2s`$ capacity inequalities. Among the admissible pairs, n have |A| = 1 and B = ∅, n have A
the set of all sinks and |B| = n − 1, and $`(2^n-2)^2`$ have A and B nonempty and proper.

## 2. The codegree

An integer forward vector z is a **strict interior point** of the dilate
$`k\,𝒫_{n,R,s}`$, written k·𝒫 below,
(`MacdonaldFlow.IsStrictInteriorPoint k z`) if z is conserved, $`z_e\ge 1`$ on every forward
edge, $`z_d\le k-1`$ on every direct edge, and

```math
\mathrm{cut}_{A,B}(z)\le k\,s\,\lvert A\rvert\,(n-\lvert B\rvert)-1
```

for every (A, B) other than (∅, ∅) and (all sinks, all sources). These are the integer forms
of the strict inequalities of k·𝒫. Put

```math
m(n,R):=R+\left\lceil \lfloor R^2/2\rfloor/n\right\rceil
```

(`MacdonaldFlow.codegreeLoad`).

**Theorem 2.** Let n, R, s ≥ 1.

1. For every natural number k, a strict interior point of k·𝒫 exists if and only if k ≥ 2
   and $`m(n,R)+1\le (k-1)\,s\,n`$ (`MacdonaldFlow.exists_isStrictInteriorPoint_iff`).
2. The least such k is $`1+\lceil (m(n,R)+1)/(sn)\rceil`$ (`MacdonaldFlow.codegree`,
   `MacdonaldFlow.isLeast_codegree`).

The least k is the codegree of $`𝒫_{n,R,s}`$, the least k for which the relative interior of
k·𝒫 has a lattice point, once the strict interior points are identified with the lattice
points of the relative interior. The construction below gives a point strict in every
inequality, and Theorem 1.5 gives one for 𝓛, but the comparison with `intrinsicInterior` is
not formalized.

### Necessity

A direct edge has $`1\le z_d\le k-1`$, so k ≥ 2. The cut (all sinks, all sources but j)
gives $`c_j\le ksn-1`$. Source j has ns direct edges of value at least 1, so it sends at most
$`(k-1)sn-1`$ to the intermediate vertices. Internal edges only go forward. Summing the
balance conditions at the first h := ⌊R/2⌋ intermediate vertices shows that they receive at
least nh + 2h(R − h) from the sources, and every later vertex receives at least n. So the
sources send at least $`nR+\lfloor R^2/2\rfloor`$ in total (`MacdonaldFlow.source_total_ge`),
and some source sends at least m(n, R). Hence $`m(n,R)\le (k-1)sn-1`$
(`MacdonaldFlow.le_of_isStrictInteriorPoint`).

### Sufficiency

The vector `MacdonaldFlow.interiorPoint` is 1 on every internal and direct edge. The
intermediate vertex t, numbered from zero, receives $`n+2(R-2t-1)^+`$ from the sources and
sends $`n+2(2t+1-R)^+`$ to the sinks. This balances the 2t internal edges entering t and the
2(R − 1 − t) leaving it. The extra units on each side number ⌊R²/2⌋ in total, and they are
dealt to the sources, and to the sinks, in turn. So each source and each sink receives
$`R+\lfloor\lfloor R^2/2\rfloor/n\rfloor`$ or one more from the intermediate vertices. With
e := ⌊R²/2⌋ mod n, exactly the sources and sinks with index below e receive one more. The
table $`(r_i+c_j)/n-(\sum_ir_i)/n^2`$ has these margins, and each entry lies strictly between
0 and ks when $`m(n,R)+1\le (k-1)sn`$. So every nontrivial cut is strict
(`MacdonaldFlow.cutValue_lt_of_table`, `MacdonaldFlow.isStrictInteriorPoint_interiorPoint`).

## 3. Checks

[`checks/check_flow_facets_codegree.py`](../../checks/check_flow_facets_codegree.py)
computes the facets by exact redundancy elimination (Sage with the PPL backend) and the
codegree by integer feasibility of the strict inequalities. Command, from the repository
root:

```bash
sage -python checks/check_flow_facets_codegree.py both n R s
```

On 18 December 2026 every computed value equalled the formula. The facet counts, split into
nonnegativity, capacity and cut inequalities, were 20 (8, 4, 8) for (n, R, s) = (2, 1, 1),
26 (14, 4, 8) for (2, 2, 1), 28 (12, 8, 8) for (2, 1, 2), 34 (18, 8, 8) for (2, 2, 2),
66 (15, 9, 42) for (3, 1, 1), 74 (23, 9, 42) for (3, 2, 1), 84 (24, 18, 42) for (3, 1, 2),
34 (22, 4, 8) for (2, 3, 1), 244 (24, 16, 204) for (4, 1, 1), 84 (33, 9, 42) for (3, 3, 1)
and 254 (34, 16, 204) for (4, 2, 1). In each case the cut inequalities that remain are
exactly those of the admissible pairs. The codegree matched the formula for the 28 cases
listed in the script, among them 9 for (1, 3, 1), 14 for (1, 4, 1), 9 for (2, 6, 1) and
10 for (1, 5, 2).

## Lean declarations

| Result | Lean |
| --- | --- |
| Description by 𝓛 | `MacdonaldFlow.mem_polytope_iff_facetIneq` |
| Witnesses | `MacdonaldFlow.exists_facet_witness` |
| Irredundancy | `MacdonaldFlow.exists_violating` |
| Distinct faces and their number | `MacdonaldFlow.face_injective`, `MacdonaldFlow.ncard_faces` |
| Number of inequalities | `MacdonaldFlow.card_facetIneq`, `MacdonaldFlow.card_admissiblePair` |
| A point strict in every inequality | `MacdonaldFlow.exists_mem_polytope_forall_lt` |
| Strict interior points of k·𝒫 | `MacdonaldFlow.exists_isStrictInteriorPoint_iff` |
| The least such k | `MacdonaldFlow.isLeast_codegree` |

Build: `lake build StanleyConj.MacdonaldFlowFacets StanleyConj.MacdonaldFlowCodegree`.
