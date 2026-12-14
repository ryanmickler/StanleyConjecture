# Record of the first stages of the Macdonald flow polytope effort

This note records the first stages of the effort, all carried out on
13 December 2026 on the local branch `codex/macdonald-flow-polytope`.
For each stage it gives the commit, the Lean modules and main declarations,
the verification commands and their outcomes, and the exact computations
with their ranges of inputs. The stages are:

1. the construction of the flow polytope and its integrality (§1);
2. two signed sums over its lattice points (§2);
3. the wall restrictions (§3);
4. the written identification of the flow sum with a K-polynomial of the
   union tangent cone (§4) and a resolution in the three-corner example (§5);
5. the Lean formulation of the flow resolution conjecture (§6) and a
   criterion for it by stabilization (§7);
6. the lattice flag argument (§8);
7. the integration of the Plücker resolution of Gr(3,6) (§9).

Each section describes the status at its commit. Several statements that
were open or conditional there have since been proved. They are marked
**Later status**. The current status of the effort is in
[progress.md](progress.md). The Lean statement of the three equalities
between the pairing, the flow sum and the tangent cone is in
[lean_formalization.md](lean_formalization.md).

The branch started at `7b6c069` on `codex/stanley-ec-integration`. It uses
the pinned Lean 4.34.0-rc2 toolchain and Axiom Math EnumerativeCombinatorics
at `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. No dependencies changed. The
check scripts were then in `tools/`. They are now in `checks/`, and
`check_flow_jets.py` and `check_flow_literature.py` are now
`check_flow_lattice_flags.py` and `check_flow_positivity.py`. The commands
below give the current paths. Lists of declaration names inside command
blocks are as they were run. Several of these declarations were renamed on
14 December 2026; [progress.md](progress.md#documentation-and-renames-on-14-december-2026)
lists the renames, and the prose of this record uses the current names.

## Later status in brief

* At `1756f3f`,
  [`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
  proves the signed edge and block formula of §2 for every triple, with no
  word hypotheses and no admissions. The two word comparisons left open in
  §2 are proved by
  [`MacdonaldFlow.clearedWordIdentity`](../../../StanleyConj/MacdonaldFlowKernelClearing.lean)
  and [`MacdonaldFlow.stripShiftIdentity`](../../../StanleyConj/MacdonaldFlowStripShift.lean).
* At `0b76acc`, both wall restrictions of §3 apply to the lattice sum
  without word hypotheses, by
  [`MacdonaldFlow.Wall.latticeSum_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
  and the results after it in the same module.
* At `39c70af`,
  [`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
  constructs, for nonempty inputs on ordinary Schur support, one graded
  presentation of the union tangent cone in which the three equalities hold
  for every Macdonald family.
  [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
  proves `MacdonaldFlow.Cone.AmbientSpaceTheorem`, an open proposition in
  §6. Both results use Claim K. Their only transitive admissions are the
  two cited Haiman inputs
  `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
  `UnionCorr.haiman2001_theorem_2_monomial_fibre`.
* The propositions `MacdonaldFlow.Cone.FlowResolutionConjecture`,
  `MacdonaldFlow.Cone.GradedResolutionTheorem` and
  `MacdonaldFlow.Cone.FreeDiagramFormula` remain unproved in Lean, and no
  `Gr36.Resolution.Selection` has been constructed.

## Notation

Partitions are in row notation, and diagrams are drawn in French notation
with the longest row at the bottom. For a partition ρ, $`\rho'_j`$ is the
height of its column j, with columns numbered from 1. Lean numbers columns
from zero, so $`\rho'_{j+1}`$ is `ρ.colLen j`.

* A **triple** $T=(\mu,\nu;\lambda)$ has first input μ, second input ν and
  output λ. Put $k:=|\mu|$.
* The **integral Macdonald pairing** is
  $G_T:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$, where $J_\rho$ is the
  integral form of the Macdonald polynomial and the scalar product is the
  (q,t)-scalar product of Macdonald, *Symmetric Functions and Hall
  Polynomials*, 2nd ed. (1995), VI. In Lean it is
  `macPair macQ macT P μ ν lam` for a family P satisfying
  `SymFun.IsMacdonaldP macQ macT P`. Put $u:=t^{-1}$ and $\beta:=qu=q/t$.
* The triple has **ordinary Schur support** if the Littlewood–Richardson
  coefficient $c^{\lambda}_{\mu\nu}$ is positive
  ([`MacdonaldFlow.SchurSupported`](../../../StanleyConj/MacdonaldFlowCone.lean)).
  This allows multiplicities greater than one. It implies
  $|\lambda|=k+|\nu|$ and $\nu\subseteq\lambda$.
* A **growing column** is a column of λ that contains a cell of λ/ν.
  Write n for the number of growing columns and h for the list of their
  numbers of added cells. Put $R:=k-\mu'_1$, the number of cells of μ
  outside its first column, and $s:=\mu'_2$, the height of the second
  column of μ. The number s is the **capacity**.
* The triple has **excess overlap**
  ([`MacdonaldFlow.ExcessOverlap`](../../../StanleyConj/MacdonaldFlowPairing.lean))
  if the cells of λ/ν in two consecutive columns have more than s rows in
  common, that is, $`\lambda'_{b+2}>\nu'_{b+1}+s`$ for some $`b\ge0`$.
* **The flow network and the polytope.** The network has n sources, n
  sinks and R intermediate vertices in a fixed order. Each source has an
  edge to each intermediate vertex, and each intermediate vertex has an
  edge to each sink. Each source and sink are joined by s direct
  edges of capacity one, one for each **level** $0\le p < s$. For each
  pair of intermediate vertices there are two parallel edges, distinguished
  by a label, from the earlier vertex to the later one. These are the
  **forward edges**. Add a return edge of capacity s from each sink to each
  source. A circulation is a nonnegative flow with conservation at every
  vertex. The **projected flow polytope** $𝒫_{n,R,s}$ consists of the
  restrictions of circulations to the forward edges
  ([`MacdonaldFlow.polytope`](../../../StanleyConj/MacdonaldFlowPolytope.lean)).
  For a triple, [`MacdonaldFlow.triplePolytope`](../../../StanleyConj/MacdonaldFlowPolytope.lean)
  uses the n, R and s of the triple. The values of a circulation on the
  return edges form its **return table**. A **projected flow** is an
  integral point of $𝒫_{n,R,s}$. It is counted once, however many return
  tables complete it. [three_computations.md, §2](three_computations.md#2-where-the-polytope-comes-from)
  describes the construction with pictures.
* **Margins.** For a forward flow F, $r_i(F)$ is the total flow into sink i
  and $c_j(F)$ the total flow out of source j, including the direct edges.
  The **through margins** exclude the direct edges. The **direct mask** of
  a projected flow is its 0–1 vector of values on the direct edges.
* **Physical nodes.** Let the j-th growing column, counted from zero, be
  column b of λ, where b is counted from zero over all columns. Put
  $`L:=\lambda'_{b+1}`$ and $`V:=\nu'_{b+1}`$. The physical nodes of this
  column are the values $X_j:=q^{-b}u^{-L}$ of the source variable and
  $Z_j:=q^{1+b}u^{1+V}$ of the sink variable
  ([`MacdonaldFlow.Xnode`](../../../StanleyConj/MacdonaldFlowWeights.lean)
  and [`MacdonaldFlow.Znode`](../../../StanleyConj/MacdonaldFlowWeights.lean)).
  The index b counts the columns between growing columns, so it can differ
  from j.
* **Words.** A **word** is a partition κ with at most s rows and at most R
  cells ([`MacdonaldFlow.words`](../../../StanleyConj/MacdonaldFlowInput.lean)).
  A row of length m corresponds to a block of m intermediate vertices.
  The **mixed word** of κ is $`e_{k-|\kappa|}\,g_\kappa`$, the
  elementary symmetric function of degree $k-|\kappa|$ times the product
  of Macdonald's functions $g_d$ over the row lengths d of κ
  ([`MacdonaldFlow.mixedWord`](../../../StanleyConj/MacdonaldFlowInput.lean)).
  The **input coefficient** of κ is the coefficient of its mixed word in
  the expansion of $(-1)^kJ_\mu$
  ([`MacdonaldFlow.inputCoeff`](../../../StanleyConj/MacdonaldFlowInput.lean)).
* **The edge and block weight and the cleared numerator.** For a word κ,
  the weight `MacdonaldFlow.wordWeight` of a projected flow is a product of
  edge factors and one factor for each block of κ. The **signed edge and
  block weight** $W_\mu(F)$ is the sum of these weights over all words,
  with the input coefficients of μ
  ([`MacdonaldFlow.signedWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean)).
  The **cleared numerator** $𝒩_s(T)$ is the sum of
  $`W_\mu(F)\,Z^{r(F)}X^{c(F)}`$ over the projected flows, evaluated at the
  physical nodes. It is (2) of
  [ambient_theorem.md, §1](ambient_theorem.md#1-the-two-formulas-and-the-result).
* **The endpoint factor** is $`E_s:=(B/A)\,C_{h,s}`$ of (3) in
  [ambient_theorem.md, §1](ambient_theorem.md#1-the-two-formulas-and-the-result)
  ([`MacdonaldFlow.endpointFactor`](../../../StanleyConj/MacdonaldFlowWeights.lean)).
  Here B is a product of reversed hooks of ν and λ, A is a product over
  pairs of growing columns, and $C_{h,s}$ is a product, over every sink i
  and source j, of a correction depending on the added height of the
  source column and on $Z_iX_j$. The factor vanishes exactly when the
  triple has excess overlap
  ([`MacdonaldFlow.endpointFactor_eq_zero_iff`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean),
  a later result).
* The **union correspondence** is the closure, in the product of the
  Hilbert schemes of k, $|\nu|$ and $|\lambda|$ points in the plane, of
  the triples $(Z_1,Z_2,Z_1\cup Z_2)$ with $Z_1$ and $Z_2$ disjoint. Its
  scheme-theoretic tangent cone at the monomial triple is
  $`\mathrm{TC}_{T}`$, in the tangent space $`V_T`$ of the product.
  **Claim K** expresses $`G_T`$ as a signed monomial times the
  K-polynomial of $`\mathrm{TC}_{T}`$ divided by that of $`V_T`$, as stated
  in the note on
  [the K-theoretic Grojnowski union theorem](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k).

### Notes on unpushed branches

Several citations refer to notes that exist only on unpushed local
branches. Read one with `git show <commit>:notes/<file>` in any worktree of
this clone.

| Note | Title | Branch | Commit |
|---|---|---|---|
| `bdd_flow_precedents.md` | *A bounded polytope for the Macdonald pairing and its precedents* | `codex/bdd-circular-lattice` | `18994f9` |
| `bdd_flow_examples.md` | *Checking the projected polytope and computing Macdonald pairings* | `codex/bdd-circular-lattice` | `99aefe1` |
| `bdd_first_column.md` | *The first column as a polynomial parameter* | `codex/bdd-circular-lattice` | `8ee4644` |
| `bdd_kernel_flows.md` | *Flow polytopes for arbitrary inputs and a positive formula for two shifts* | `codex/bdd-circular-lattice` | `fd31fdf` |
| `bdd_triple_kernel.md` | *A lattice sum for every integral Macdonald pairing* | `codex/bdd-circular-lattice` | `f8eca6e` |
| `bdd_lattice_diagrams.md` | *Lattice diagrams for every Macdonald triple* | `codex/bdd-circular-lattice` | `1a5ac5d` |
| `bdd_shifts.md` | *Extracting a Macdonald difference operator coefficient for an arbitrary triple* | `codex/bdd-circular-lattice` | `e8b6749` |
| `bdd_route_walls.md` | *Wall factorization on a single route triangulation* | `codex/bdd-circular-lattice` | `b0e09dd` |
| `bdd_route_faces.md` | *The kernel on each open face of a route triangulation* | `codex/bdd-circular-lattice` | `6a0db2d` |
| `bdd_module.md` | *The union germ from the module of a skew diagram* | `codex/stanley-83` | `98eda0f` |

The commits `8ee4644` and `e8b6749` are also on `codex/stanley-83`.

## 1. The polytope and its integrality

Import `StanleyConj.MacdonaldFlowCuts` at
`2bb52d0bcf01a41d2ae755026bc12a1823838a1f` for all four modules below. The
same commit adds that import to `StanleyConj.lean`. The construction follows
the note `bdd_flow_precedents.md`, §1, on the unpushed branch
`codex/bdd-circular-lattice` (commit `18994f9`), and is described on this
branch in [three_computations.md, §2](three_computations.md#2-where-the-polytope-comes-from).
The results hold for all natural numbers n, R and s.

* [IntegralCirculation](../../../StanleyConj/IntegralCirculation.lean)
  proves [`MacdonaldFlow.Network.isIntegralPolytope_box`](../../../StanleyConj/IntegralCirculation.lean):
  for a finite directed multigraph with integer lower and upper bounds on
  the edges, the polytope of bounded circulations is the convex hull of its
  integral points. At an extreme point a cut isolates any edge with
  fractional flow, and conservation across that cut makes the flow
  integral. Fixing the integer values on the retained edges then gives
  [`MacdonaldFlow.Network.mem_latticePoints_projection_iff`](../../../StanleyConj/IntegralCirculation.lean):
  an integral vector on the retained edges extends to a real circulation
  exactly when it extends to an integral one.
* [MacdonaldFlowPolytope](../../../StanleyConj/MacdonaldFlowPolytope.lean)
  defines the network and [`MacdonaldFlow.triplePolytope`](../../../StanleyConj/MacdonaldFlowPolytope.lean).
  [`MacdonaldFlow.mem_box_iff`](../../../StanleyConj/MacdonaldFlowPolytope.lean)
  proves that the upper bound $n^2s$ imposed on the forward edges other
  than the direct edges is redundant.
  [`MacdonaldFlow.triplePolytope_integral`](../../../StanleyConj/MacdonaldFlowPolytope.lean)
  proves that the polytope is nonempty and is an integral polytope in the
  sense of `EnumerativeCombinatorics.IsIntegralPolytope`.
  [`MacdonaldFlow.mem_latticePoints_iff`](../../../StanleyConj/MacdonaldFlowPolytope.lean)
  identifies its integral points with the integral forward vectors that
  admit an integral return table.
  [`MacdonaldFlow.latticeSum`](../../../StanleyConj/MacdonaldFlowPolytope.lean)
  sums a given weight once over each projected flow.
* [MacdonaldReturnTable](../../../StanleyConj/MacdonaldReturnTable.lean)
  proves [`MacdonaldFlow.Table.exists_iff`](../../../StanleyConj/MacdonaldReturnTable.lean):
  for a nonnegative common capacity s, a real table with entries in
  $[0,s]$ and prescribed row and column sums exists exactly when the two
  totals agree and the cut inequalities below hold. The proof minimizes
  the sum of squared errors in the margins over the box of tables.
* [MacdonaldFlowCuts](../../../StanleyConj/MacdonaldFlowCuts.lean) proves
  [`MacdonaldFlow.mem_polytope_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean),
  [`MacdonaldFlow.mem_flows_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean)
  and [`MacdonaldFlow.exists_integral_return_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean).
  These give Proposition 1 of the note `bdd_flow_examples.md`, §1, on the
  unpushed branch `codex/bdd-circular-lattice` (commit `99aefe1`). A
  forward vector belongs to the polytope exactly when it is nonnegative,
  has values at most one on the direct edges, satisfies conservation at
  the intermediate vertices, and its sink margins r and source margins c
  satisfy the following inequality for every set I of sinks and every set
  J of sources.

```math
\sum_{i\in I}r_i-\sum_{j\in J}c_j\le s\,\lvert I\rvert\,(n-\lvert J\rvert)
```

### Verification

`lake build` passed with 10,341 jobs. `scripts/audit.sh`,
`tools/check_layers.sh` and `python3 scripts/sorry_report.py --strict`
passed. The repository's 17 existing admissions were unchanged. For the 13
declarations in the command below, `#print axioms` reported only `propext`,
`Classical.choice` and `Quot.sound`, and all 13 `#sorry_deps` lists were
empty. The command uses the definition of `#sorry_deps` in
`tools/SorryDeps.lean`.

```sh
audit=$(mktemp -d)/FlowAudit.lean
sed -e 's/^import StanleyConj$/import StanleyConj.MacdonaldFlowCuts/' \
    -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean > "$audit"
for name in Network.balanced_iff Network.isIntegralPolytope_box \
  Network.mem_latticePoints_projection_iff mem_box_iff isIntegralPolytope \
  triplePolytope_integral polytope_zero_capacity mem_latticePoints_iff \
  Table.exists_iff mem_polytope_iff_cuts mem_flows_iff_cuts \
  exists_integral_return_iff_cuts latticeSum
do
  echo "#print axioms MacdonaldFlow.$name" >> "$audit"
  echo "#sorry_deps MacdonaldFlow.$name" >> "$audit"
done
lake env lean "$audit"
```

The two Lean evaluations below check the indexing. The first gives
`(2, 1, 1, 8)`: the values n = 2, R = 1 and s = 1 and the number 8 of
forward edges for $T=((2,1),(1);(2,2))$. The second gives `(6, 26, 30)`:
the numbers of internal, forward and all edges for
$(n,R,s)=(2,3,2)$.

```lean
import StanleyConj.MacdonaldFlowCuts

open MacdonaldFlow YoungDiagram

#eval
  let μ := ofRowLens [2,1] (by decide)
  let ν := ofRowLens [1] (by decide)
  let lam := ofRowLens [2,2] (by decide)
  (growingColumns ν lam, μ.size - μ.length, μ.colLen 1,
    Fintype.card (TripleForward μ ν lam))
#eval (Fintype.card (Internal 3), Fintype.card (Forward 2 3 2),
  Fintype.card (Edge 2 3 2))
```

### Results outside this construction

The finite index set of projected flows is noncomputable. Dimension and
Ehrhart results are not proved. An optional build of
`EnumerativeCombinatorics.Polyhedral.EhrhartQuasipolynomial` failed in
`RationalSeries.MinimalRecurrence` at line 167 on the pinned toolchain.
The construction uses `EnumerativeCombinatorics.Definitions` and builds
independently of that module.

## 2. Two signed sums over the projected flows

Import `StanleyConj.MacdonaldFlowClearing` at
`34e7fdee996abb85b8476839414d3be85c454681` for all the results below.
`StanleyConj.lean` imports that module.

### The Pieri sum, proved for every triple

Let P be a family satisfying `SymFun.IsMacdonaldP macQ macT P`.
[`MacdonaldFlow.macPair_eq_pieri_latticeSum`](../../../StanleyConj/MacdonaldFlowPieri.lean)
proves that $G_T$ is the sum over the projected flows of the weight
[`MacdonaldFlow.signedPieriWeight`](../../../StanleyConj/MacdonaldFlowPieri.lean),
for every triple. A horizontal strip chooses a subset of the growing
columns. The step number and the subset specify the occupied diagonal
direct edges, so a chain of strips is recorded by a projected flow. The
weight of a projected flow sums the Pieri coefficients of the chains with
that record. It depends on both endpoint diagrams. The proof uses
Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
VI (6.19), pp. 338–339, and VI (6.24)(i),(iv), pp. 340–341, which are
proved in the library.

### The edge and block formula, conditional at this commit

The proposed weight $W_\mu$ does not depend on the endpoints once n is
fixed. For a nonempty first input with $|\lambda|=k+|\nu|$ and
$\nu\subseteq\lambda$, the proposed formula is $`G_T=(B/A)\,C_{h,s}\,𝒩_s(T)`$,
that is,

```math
G_T=\frac{B}{A}\,C_{h,s}\sum_{F\in𝒫_{n,R,s}\cap ℤ^{ℰ}}W_\mu(F)\,Z^{r(F)}X^{c(F)},
```

where ℰ is the set of forward edges. The Lean definition
[`MacdonaldFlow.flowPairing`](../../../StanleyConj/MacdonaldFlowPairing.lean)
also covers the remaining cases. For an empty first input it is the
integral norm of λ if $\nu=\lambda$ and zero otherwise. If the sizes do
not match or ν is not contained in λ, it is zero. The following results
relate it to the Pieri evaluation.

* [MacdonaldFlowInput](../../../StanleyConj/MacdonaldFlowInput.lean)
  proves [`MacdonaldFlow.input_expansion`](../../../StanleyConj/MacdonaldFlowInput.lean)
  by solving vertical Pieri at the actual height of the first column. A
  nonleading output has a strictly taller first column and a weakly
  shorter second column. The resulting finite recursion expresses
  $(-1)^kJ_\mu$ as a sum of the mixed words $`e_{k-|\kappa|}\,g_\kappa`$ with
  the input coefficients. This specializes the recursion in the note
  `bdd_first_column.md`, §§1–2, (1)–(3), on the unpushed branch
  `codex/bdd-circular-lattice` (commit `8ee4644`).
* [MacdonaldFlowWeights](../../../StanleyConj/MacdonaldFlowWeights.lean)
  defines [`MacdonaldFlow.signedWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean)
  using the boundary, A, B, direct and block factors of the note
  `bdd_kernel_flows.md`, §1, (1), on the unpushed branch
  `codex/bdd-circular-lattice` (commit `fd31fdf`). It defines the sorted
  physical nodes, the reversed hooks and the correction of the note
  `bdd_triple_kernel.md`, §2, (3)–(4), on the same branch (commit
  `f8eca6e`). [`MacdonaldFlow.sum_by_margins`](../../../StanleyConj/MacdonaldFlowWeights.lean)
  groups the weights by margins.
  [`MacdonaldFlow.endpointSum_eq_sum_words`](../../../StanleyConj/MacdonaldFlowWeights.lean)
  writes the flow sum as a combination of word sums with the input
  coefficients.
* [MacdonaldFlowEndpoint](../../../StanleyConj/MacdonaldFlowEndpoint.lean)
  proves [`MacdonaldFlow.path_cancellation`](../../../StanleyConj/MacdonaldFlowEndpoint.lean)
  for every word with at most s blocks: the endpoint factor times the
  shift sum of the cleared product equals B/A times the shift sum of the
  residual strip product. The normalized factors cannot vanish below the
  column height, and the linear factors cannot vanish at or above it.
  Shifts past the height give zero. This proves the cancellation in
  `bdd_triple_kernel.md` (`f8eca6e`), §5, including overlapping columns.
* [MacdonaldFlowPairing](../../../StanleyConj/MacdonaldFlowPairing.lean)
  proves [`MacdonaldFlow.macPair_eq_endpointSum_overlap`](../../../StanleyConj/MacdonaldFlowPairing.lean)
  for a nonempty first input with excess overlap: both sides vanish, for
  separate reasons. The module states the two word comparisons
  [`MacdonaldFlow.ClearedWordIdentity`](../../../StanleyConj/MacdonaldFlowPairing.lean)
  and [`MacdonaldFlow.StripShiftIdentity`](../../../StanleyConj/MacdonaldFlowPairing.lean)
  as propositions.
* [MacdonaldFlowClearing](../../../StanleyConj/MacdonaldFlowClearing.lean)
  proves [`MacdonaldFlow.clearedWordIdentity_empty`](../../../StanleyConj/MacdonaldFlowClearing.lean)
  for the empty word by summing over all binary choices of direct edges,
  and [`MacdonaldFlow.comparisons_width`](../../../StanleyConj/MacdonaldFlowClearing.lean)
  when some block is larger than n. The conditional theorem is
  [`MacdonaldFlow.macPair_eq_flowPairing_of_fittingWords`](../../../StanleyConj/MacdonaldFlowClearing.lean):
  the hypothesis [`MacdonaldFlow.FittingWordComparisons`](../../../StanleyConj/MacdonaldFlowClearing.lean)
  implies $G_T$ = `flowPairing`.

### Comparisons outstanding at this commit

The hypothesis `MacdonaldFlow.FittingWordComparisons` asks for both word
comparisons only for words with nonzero input coefficient, for triples with
matching sizes, $\nu\subseteq\lambda$, a nonempty first input, no excess
overlap and every block of size at most n.

1. `MacdonaldFlow.ClearedWordIdentity` for nonempty fitting words equates
   the edge and block sum with the finite shifted product. The proposed
   next step was the inversion of a constant term for one block in
   `bdd_kernel_flows.md` (`fd31fdf`), §2, (3)–(4), followed by (5) there
   and the bound on the support of the projection.
2. `MacdonaldFlow.StripShiftIdentity` identifies the residual shift sum
   with the Pieri products, including for the empty word. The remaining
   argument was the comparison of hooks for pairs of columns and the
   evaluation on strips in the note `bdd_shifts.md`, §§2–3, on the
   unpushed branch `codex/bdd-circular-lattice` (commit `e8b6749`).

Neither comparison was admitted. Both were explicit propositions. A clean
axiom check of the conditional theorem proves the implication only.

**Later status.** Both comparisons are proved:
[`MacdonaldFlow.clearedWordIdentity`](../../../StanleyConj/MacdonaldFlowKernelClearing.lean)
for every word of size at most R and length at most s, and
[`MacdonaldFlow.stripShiftIdentity`](../../../StanleyConj/MacdonaldFlowStripShift.lean)
for $\nu\subseteq\lambda$ with $k+|\nu|=|\lambda|$ and words of size at most $k$. [`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
proves $G_T$ = `flowPairing` for every triple without hypotheses.

### Verification of the signed sums

`lake build` passed with 10,347 jobs. The layer and source audits passed.
`python3 scripts/sorry_report.py --strict` found the same 17 admissions,
14 cited and 3 published with our part. The 24 declarations in the command
below all reported only `propext`, `Classical.choice` and `Quot.sound` and
empty `#sorry_deps` lists.

```sh
audit=$(mktemp -d)/SignedFlowAudit.lean
sed -e 's/^import StanleyConj$/import StanleyConj.MacdonaldFlowClearing/' \
    -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean > "$audit"
for name in skipped_bounds horizontal_expansion input_expansion signedWeight \
  sum_by_margins endpointSum_eq_sum_words recordFlow_mem pieriSum_eq \
  macPair_eq_sum_pieri macPair_eq_pieri_latticeSum macPair_empty pieriSum_vanish \
  normalized_ne linear_ne prefactor_mul_clearedProduct path_cancellation \
  macPair_overlap prefactor_overlap macPair_eq_endpointSum_overlap \
  macPair_eq_flowPairing_of_wordComparisons empty_word_kernel \
  clearedWordIdentity_empty comparisons_width macPair_eq_flowPairing_of_fittingWords
do
  echo "#print axioms MacdonaldFlow.$name" >> "$audit"
  echo "#sorry_deps MacdonaldFlow.$name" >> "$audit"
done
lake env lean "$audit"
```

## 3. Wall restrictions

The aim of this stage was to compute the restrictions of the cleared finite
operator to the walls using one triangulation, and to identify the forced
factors in the flow sum. The source is the note `bdd_route_walls.md`,
§§1–4, on the unpushed branch `codex/bdd-circular-lattice` (commit
`b0e09dd`), with the open faces of the note `bdd_route_faces.md`, §1, on
the same branch (commit `6a0db2d`). The manuscript reference is Mickler,
*Macdonald Littlewood-Richardson coefficients via congruences*, file
`hidden_structure_2/wall_factorization_2.tex` in the companion research
repository, version of 7 December 2026, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, section
*Wall factorization via triangulations*, `lem:starproj` and
`thm:wallfacttri`. The extension to route flows and to both kinds of wall
is in the two notes.

### The finite operator and the physical nodes

The **lattice diagram** has a site $(i,j,p)$ for each sink i, source j and
level $0\le p < s$. Put $M_{ij}:=Z_iX_j$. The site $(i,j,p)$ is on an
**upper wall** if $u^pM_{ij}=1$ and on a **lower wall** if
$u^pM_{ij}=\beta$. The **double star** $D_{ij}$ consists of the sites in
lattice row i or lattice column j, with the pivot $(i,j)$ counted once.
Let N be the cleared sum of operator words of length at most s, with
arbitrary input coefficients. For every $0\le p < s$ the following are
exact equalities over $ℚ(q,t)$. The residual sums U and V record, at each
step, whether column j is selected.

$$ u^p M_{ij}=1\quad\Longrightarrow\quad N=\left(\prod_{e\in D_{ij}}\prod_{h=0}^p(1-u^h M_e/\beta)\right)U. $$

$$ u^p M_{ij}=\beta\quad\Longrightarrow\quad N=\left(\prod_{e\in D_{ij}}\prod_{h=p}^{s-1}(1-u^h M_e)\right)V. $$

Import [StanleyConj.MacdonaldFlowWalls](../../../StanleyConj/MacdonaldFlowWalls.lean)
at `b8eb05a1725b6593aa70afd3a9c5f3b4377ee880`.
[`MacdonaldFlow.Wall.shiftSum_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
and [`MacdonaldFlow.Wall.numerator_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
give the cleared form of `bdd_route_walls.md` (`b0e09dd`), §4, Theorem 5,
(11)–(14). The proof uses
[MacdonaldWallFactors](../../../StanleyConj/MacdonaldWallFactors.lean) for
the terminal product and [MacdonaldWallWalk](../../../StanleyConj/MacdonaldWallWalk.lean)
for the change at a single selection. The difference between the numbers of
selections of another column and of column j determines which interaction
factors belong to the forced product. The residual keeps the interactions
on the board with row i and column j deleted, and one factor for each
remaining column. The two specializations
[`MacdonaldFlow.Wall.upper_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
and [`MacdonaldFlow.Wall.lower_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
give the displayed products.
[`MacdonaldFlow.Wall.paired_vanishing`](../../../StanleyConj/MacdonaldFlowWalls.lean)
proves that N vanishes when a lower wall of level at most p lies in the
same lattice row or column as the upper wall.

The formulas apply to the finite expressions, with Lean's field division,
at arbitrary nodes. At a pole they do not compute a limit of an uncleared
rational function. The statement after (14) of `bdd_route_walls.md` on the
greatest common divisor in the independent Laurent variables has only a
written proof.

Import [StanleyConj.MacdonaldPhysicalWalls](../../../StanleyConj/MacdonaldPhysicalWalls.lean)
at `18dba17519b5ee44f704ce040354c72f9920a737`. For $\nu\subseteq\lambda$,
let i and j index the increasing list of growing physical columns.
[`MacdonaldFlow.Wall.physical_upper_iff`](../../../StanleyConj/MacdonaldPhysicalWalls.lean)
proves that the upper wall occurs at the physical nodes exactly when source
j is one physical column to the right of sink i and the two skew columns
overlap in exactly $p+1$ rows.
[`MacdonaldFlow.Wall.physical_lower_iff`](../../../StanleyConj/MacdonaldPhysicalWalls.lean)
proves that the lower wall occurs exactly when $i=j$ and p is the number of
cells added to that column.
[`MacdonaldFlow.Wall.excessOverlap_iff_upper`](../../../StanleyConj/MacdonaldPhysicalWalls.lean)
identifies excess overlap with an upper wall at a level $p\ge s$, which
lies in the endpoint correction.
[`MacdonaldFlow.Wall.physical_window_ne`](../../../StanleyConj/MacdonaldPhysicalWalls.lean)
and [`MacdonaldFlow.Wall.physical_residual`](../../../StanleyConj/MacdonaldPhysicalWalls.lean)
prove that the forced product is nonzero at the physical nodes and allow
division by it. Neither the endpoint factor nor the residual is asserted
to be nonzero.

### Two applications with separate hypotheses

The operator result does not depend on either word comparison of §2. The
physical formulas use the endpoint factor defined in
[MacdonaldFlowWeights](../../../StanleyConj/MacdonaldFlowWeights.lean),
which includes the hook ratio and the correction. Both lie outside the
lattice window.

* [`MacdonaldFlow.Wall.endpointSum_factorization`](../../../StanleyConj/MacdonaldFlowWalls.lean)
  in `StanleyConj.MacdonaldFlowWalls` at `b8eb05a` factors the signed edge
  sum, assuming `MacdonaldFlow.ClearedWordIdentity` for the words with
  nonzero input coefficient. The empty word and blocks larger than n are
  covered by `StanleyConj.MacdonaldFlowClearing`.
* Import [StanleyConj.MacdonaldPairingWalls](../../../StanleyConj/MacdonaldPairingWalls.lean)
  at `6892477f78eb334d28b9ad2d5087a6daa518fe97`.
  [`MacdonaldFlow.Wall.macPair_eq_numerator`](../../../StanleyConj/MacdonaldPairingWalls.lean)
  and [`MacdonaldFlow.Wall.macPair_factorization`](../../../StanleyConj/MacdonaldPairingWalls.lean)
  assume a Macdonald family P, a nonempty first input and
  [`MacdonaldFlow.Wall.StripEvaluations`](../../../StanleyConj/MacdonaldPairingWalls.lean).
  This last hypothesis asks for `MacdonaldFlow.StripShiftIdentity` only on
  nonzero fitting words without excess overlap.
  [`MacdonaldFlow.Wall.stripEvaluations_of_fittingWords`](../../../StanleyConj/MacdonaldPairingWalls.lean)
  deduces it from `MacdonaldFlow.FittingWordComparisons` for a triple with
  matching sizes and $\nu\subseteq\lambda$. No edge comparison is needed
  for this implication.

**Later status.** Both hypotheses are now theorems (§2, Later status).
[MacdonaldFlowLatticeWalls](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
proves the wall restrictions for the lattice sum directly, by
`MacdonaldFlow.Wall.latticeSum_factorization`, and for the pairing at
matching sizes and nested endpoints, by
`MacdonaldFlow.Wall.macPair_factorization_of_nested`.

### One integral triangulation

Import [StanleyConj.MacdonaldTwoPositionWalls](../../../StanleyConj/MacdonaldTwoPositionWalls.lean)
at `5e3d915cdcb7768304c684c977d1b7350f6866b2` for the crossing, joint and
interpolation results. The input
[`MacdonaldFlow.Wall.OpenCone.Tiling`](../../../StanleyConj/MacdonaldStarProjection.lean)
is a downward-closed family of faces such that each generated point has a
unique nonnegative integral representative on the faces. This is the
property of a unimodular triangulation used in these proofs. The
statements take it as an explicit hypothesis.

* [MacdonaldOpenCones](../../../StanleyConj/MacdonaldOpenCones.lean)
  proves [`MacdonaldFlow.Wall.OpenCone.eval_identity`](../../../StanleyConj/MacdonaldOpenCones.lean)
  by finite differences on the indicator functions of open faces. At a
  multiplicative character avoiding the poles, a weighted identity of
  indicator functions gives an identity of finite products of geometric
  series. No analytic convergence is used.
  [MacdonaldStarProjection](../../../StanleyConj/MacdonaldStarProjection.lean)
  proves [`MacdonaldFlow.Wall.OpenCone.Tiling.star`](../../../StanleyConj/MacdonaldStarProjection.lean)
  in splitting coordinates: the projected star again has unique integral
  representatives.
* [MacdonaldCrossingWall](../../../StanleyConj/MacdonaldCrossingWall.lean)
  proves [`MacdonaldFlow.Wall.Board.crossing_wall`](../../../StanleyConj/MacdonaldCrossingWall.lean)
  and [`MacdonaldFlow.Wall.Board.forestStar_eq`](../../../StanleyConj/MacdonaldCrossingWall.lean).
  For a pivot whose row and column meet all labels of the opposite kind,
  the window coordinates are free. Their product times $\eta:=1-t/q$ is
  the restriction in `bdd_route_walls.md` (`b0e09dd`), §1, (1).
  [MacdonaldJointWall](../../../StanleyConj/MacdonaldJointWall.lean)
  proves [`MacdonaldFlow.Wall.Board.joint_wall`](../../../StanleyConj/MacdonaldJointWall.lean)
  in two splitting coordinates. The additional crossing coordinate, of
  character v, has support weight one, which gives the factor $1/(1-v)$
  in (3) there.
* Import [StanleyConj.MacdonaldDiagonalWall](../../../StanleyConj/MacdonaldDiagonalWall.lean)
  at `6892477f78eb334d28b9ad2d5087a6daa518fe97` for (2) of the same note.
  [`MacdonaldFlow.Wall.Diagonal.diagonal_wall`](../../../StanleyConj/MacdonaldDiagonalWall.lean)
  assumes nonnegative projected rays satisfying one inequality on the two
  disjoint lists of margins, with the required singleton and paired
  generators in their range.
  [`MacdonaldFlow.Wall.Diagonal.range_of_pairs`](../../../StanleyConj/MacdonaldDiagonalWall.lean)
  proves that the inequality suffices.
  [`MacdonaldFlow.Wall.Diagonal.split_free`](../../../StanleyConj/MacdonaldDiagonalWall.lean)
  extracts the product over the free coordinates and leaves the sum over
  sections for Γ. The separate evaluation of that sum by partial fractions
  was not proved in Lean.
* [MacdonaldWallInterpolation](../../../StanleyConj/MacdonaldWallInterpolation.lean)
  proves [`MacdonaldFlow.Wall.Crossing.interpolation`](../../../StanleyConj/MacdonaldWallInterpolation.lean).
  [MacdonaldCrossingWindowSum](../../../StanleyConj/MacdonaldCrossingWindowSum.lean)
  proves [`MacdonaldFlow.Wall.Crossing.crossingSum_eq`](../../../StanleyConj/MacdonaldCrossingWindowSum.lean)
  from one labelled board with the tiling, the face coefficients and the
  rectangle identities of
  [`MacdonaldFlow.Wall.Crossing.Data`](../../../StanleyConj/MacdonaldCrossingWindowSum.lean).
  The hypotheses require nonzero values, distinct crossing monomials and
  avoidance of the other poles.
  [`MacdonaldFlow.Wall.Crossing.two_position`](../../../StanleyConj/MacdonaldTwoPositionWalls.lean)
  proves the two algebraic identities of `bdd_route_walls.md`, §2, (6),
  assuming in addition that the square of the one-position scalar is the
  sum of the window weights.
  [`MacdonaldFlow.Wall.Crossing.double_pole_cancel`](../../../StanleyConj/MacdonaldTwoPositionWalls.lean)
  proves the cancellation of the scalar using the joint correction.
  Identifying these expressions with the actual two operators for $e_2$
  and $e_1^2$ requires the input formulas of `bdd_route_faces.md`
  (`6a0db2d`), §4, which were not formalized at this commit.

### The signed star on the forward graph

Import [StanleyConj.MacdonaldRouteSeries](../../../StanleyConj/MacdonaldRouteSeries.lean)
at `2b81696c721d4a4c5b52cf5df6c70f17f2d707d9`. The graph here is
`MacdonaldFlow.Forward n R 0`, the network without direct or return edges.
For `bdd_route_walls.md`, §3, Theorem 3,
[MacdonaldRouteFibre](../../../StanleyConj/MacdonaldRouteFibre.lean) proves
[`MacdonaldFlow.Wall.Route.projection_iff`](../../../StanleyConj/MacdonaldRouteFibre.lean),
[`MacdonaldFlow.Wall.Route.unique_base`](../../../StanleyConj/MacdonaldRouteFibre.lean)
and [`MacdonaldFlow.Wall.Route.fibre_iff`](../../../StanleyConj/MacdonaldRouteFibre.lean).
After the amounts on one route are forgotten, conservation still holds at
the positions the route does not visit. The least lift has zero amount on
the path, and every lift is the least lift plus a nonnegative integer
multiple of the unit path.

Fix a projected flow. Let $a_j$ be the signed term at the j-th translate
and v the character of the unit path.
[`MacdonaldFlow.Wall.Route.clear_series`](../../../StanleyConj/MacdonaldRouteSeries.lean)
proves the identity of formal power series

$$ (1-vT)\sum_{j\ge0}a_j T^j=a_0+(a_1-va_0)T. $$

At $v=1$, evaluating the cleared polynomial at $T=1$ gives $a_1$. This uses
the actual [`MacdonaldFlow.wordWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean),
including zero weights.

Import [StanleyConj.MacdonaldRouteWall](../../../StanleyConj/MacdonaldRouteWall.lean)
at `0b0eb6d4dcb7d8a2819fc10ceca19b97aa12cd47`.
[MacdonaldRouteStar](../../../StanleyConj/MacdonaldRouteStar.lean) uses
[`MacdonaldFlow.Wall.Route.Presentation`](../../../StanleyConj/MacdonaldRouteStar.lean),
which assumes a generating map by paths for all conserved nonnegative
integral flows, with a designated unit path. Each other generator uses the
first edge of the pivot at most once and has an edge outside that path.
Given these data and an integral tiling,
[`MacdonaldFlow.Wall.Route.Presentation.star_tiling`](../../../StanleyConj/MacdonaldRouteStar.lean)
proves that the projected star tiles the exact image. A lift whose first
amount exceeds the total flow off the path forces the pivot into every
representation.

[`MacdonaldFlow.Wall.Route.Presentation.signed_star_wall`](../../../StanleyConj/MacdonaldRouteWall.lean)
equates the cleared coefficient above with the sum over incident faces at
that projection, times the monomial of the first positive lift. This uses
the unscaled word of `bdd_kernel_flows.md` (`fd31fdf`), §1, (1). Equation
(9) of `bdd_route_walls.md` uses a scaled word and divides by η.
[`MacdonaldFlow.Wall.Route.Presentation.star_sum_eq`](../../../StanleyConj/MacdonaldRouteWall.lean)
proves that the resulting finite star sum does not depend on choices, at a
projected character away from the other poles. No averaging is used. The
construction of a path presentation and of a triangulation for every graph
is a separate problem. Grouping coincident poles after specialization, as
in `bdd_route_walls.md`, §3, Theorem 4, has only a written argument. A
single projected star can have poles at the physical nodes.

### Next step proposed at this commit

For the pairing, first prove the strip comparison from the hook ratios in
`bdd_shifts.md` (`e8b6749`), §§2–3. This removes the extra hypothesis of
`MacdonaldFlow.Wall.macPair_factorization`. For the edge sum without
endpoint dependence, the inversion of the constant term and the support
bound of §2 are also required. Both steps were later completed (§2,
Later status).

### Verification of the wall results

At `0b0eb6d4dcb7d8a2819fc10ceca19b97aa12cd47`, `lake build` passed with
10,364 jobs, and `scripts/audit.sh`, `tools/check_layers.sh` and
`python3 scripts/sorry_report.py --strict` passed. The repository had
17 direct admissions, 14 cited and 3 published with our part. None occurs
in the dependencies of the 54 declarations in the command below. For each
of them `#print axioms` reported only `propext`, `Classical.choice` and
`Quot.sound`, and `#sorry_deps` reported an empty list. This verifies the
stated implications with their explicit hypotheses.

```sh
audit=$(mktemp -d)/PolytopeWallAudit.lean
sed '/^-- congruences.tex/,$d' tools/SorryDeps.lean > "$audit"
for name in triplePolytope_integral mem_latticePoints_iff \
  mem_polytope_iff_cuts macPair_eq_pieri_latticeSum \
  macPair_eq_flowPairing_of_fittingWords Wall.extract_terminal \
  Wall.pair_transfer Wall.step_transfer Wall.pathSum_factorization \
  Wall.numerator_factorization Wall.upper_factorization \
  Wall.lower_factorization Wall.paired_vanishing \
  Wall.endpointSum_factorization Wall.Cone.exists_evaluator \
  Wall.Cone.eval_identity Wall.Cone.Tiling.star Wall.Board.crossing_wall \
  Wall.Board.forestStar_eq Wall.Board.joint_wall Wall.Crossing.interpolation \
  Wall.Crossing.atWall_eq_product Wall.Crossing.crossingSum_eq \
  Wall.Crossing.double_pole_cancel Wall.Crossing.two_position \
  Wall.Diagonal.range_of_pairs Wall.Diagonal.split_free \
  Wall.Diagonal.diagonal_wall Wall.Route.projection_iff Wall.Route.fibre_iff \
  Wall.Route.unique_base Wall.Route.term_add Wall.Route.term_succ \
  Wall.Route.clear_series Wall.Route.fibre_wall \
  Wall.stripEvaluations_of_fittingWords Wall.macPair_eq_numerator \
  Wall.macPair_factorization Wall.Crossing.crossing_eq \
  Wall.Board.joint_sub_diagonal Wall.pathSum_transfer \
  Wall.physical_upper_iff Wall.physical_lower_iff Wall.upper_lt_heights \
  Wall.excessOverlap_iff_upper Wall.physical_window_ne \
  Wall.physical_residual Wall.Route.Presentation.project_range \
  Wall.Route.Presentation.star_tiling Wall.Route.factor_term \
  Wall.Route.Presentation.starSupport_eq \
  Wall.Route.Presentation.star_coefficient \
  Wall.Route.Presentation.signed_star_wall \
  Wall.Route.Presentation.star_sum_eq
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' \
    "$name" "$name" >> "$audit"
done
lake env lean "$audit"
```

## 4. The cleared numerator and the tangent cone

The [written proof](ambient_theorem.md) and its
[exact checker](../../../checks/check_flow_tangent_cone.py) are at commit
`b5692d7c7eb36a4d1c947be5ffea20a57a3f2792`. No Lean proof or admission was
added at this stage. The question was what the cleared numerator computes
geometrically.

For nonempty inputs on ordinary Schur support, the written proof shows that
the cleared numerator is a monomial times the K-polynomial of the union
tangent cone in the representation $𝒱_s$ of (6) in
[ambient_theorem.md, §3](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone).
Write $a(\mu)$ for the total arm length of μ. Equation (4) of
[ambient_theorem.md, §1](ambient_theorem.md#1-the-two-formulas-and-the-result)
is

$$ 𝒩_s(T)=q^{a(\mu)}t^{k(k+1)/2}K_{𝒱_s}(\mathrm{TC}_{T}). $$

The image of the polytope under the margin map is the weight polytope of
the exterior algebra of the representation spanned by the direct edges. The
relation $xy^s\in I_\mu$ removes the directions beyond the capacity, and
the change of frame accounts for the quotient in (6). The proof uses the
written edge formula of `bdd_triple_kernel.md` (`f8eca6e`), §2, and of
`bdd_kernel_flows.md` (`fd31fdf`), §1, together with the slice in the note
`bdd_module.md`, §§3–6, on the unpushed branch `codex/stanley-83` (commit
`98eda0f`), and Claim K. The scope of the Lean word comparisons of §2 was
unchanged.

`python3 -B checks/check_flow_tangent_cone.py --size 12` passed for 8,583
skew pairs and 43,464 capacities. The script verifies the identities of
characters and checks two equalities of Laurent polynomials by enumerating
all projected flows: 26,732 in the three-corner Plücker example of
[ambient_theorem.md, §6](ambient_theorem.md#6-three-corners-and-the-plücker-cone)
and 194,878 in the square example of
[§7 there](ambient_theorem.md#7-a-two-by-two-square-on-a-wall). The check
with separated columns evaluates at $q=2$ and $t=3$.

The next geometric question was to explain the internal and block weights
by a complex computing the Tor character. No degeneration to a toric
variety and no basis indexed by flows has been constructed.

**Later status.** [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
proves (4) in Lean for nonempty inputs on ordinary Schur support. Its only
transitive admissions are the two cited Haiman inputs to Claim K.

## 5. A resolution for three corners

Commit `879bab156c2b2c65d16d5414fc12c0aca404abd5` contains the
[written construction](one_vertex_resolution.md), its
[checker](../../../checks/check_flow_plucker_resolution.py) and the revised
[ambient argument](ambient_theorem.md). The aim was a model, indexed by the
polytope, of the K-polynomial of the actual union tangent cone.

An independent review found (4), (6) and (8) of the ambient argument
correct under the stated support hypothesis and the written inputs. It did
not recheck every input. The revision states the closed embedding on the
cone, the twist by β on duals and the direction of the rows. It uses the
trace identity to shorten the calculation of the endpoint factor and
explains why the order of vanishing in the Jack specialization is exact.

The construction in [one_vertex_resolution.md](one_vertex_resolution.md)
uses one intermediate vertex. There the direct mask indexes the terms of a
Koszul complex of the graph equations. Differential forms give the boundary
weights on the support, and two exact sequences give the constant
correction. The cut inequalities bound the support of Tor. For every
$n\ge2$ this resolves the circular complex of ranks 1 and $n-2$ and gives
the K-polynomial of the vertical strip in (5) of that note. For the three
corners $T=((2,1),(2,1);(3,2,1))$ the complex lifts, through the two
homogeneous Plücker pivots, to a free resolution of the coordinate ring of
the cone. The two linear equations of the ambient space have weights q and
u.

* `python3 -B checks/check_flow_tangent_cone.py --size 13` passed for
  14,688 skew pairs, including 2,890 with a square, and 78,890 capacities,
  together with the two examples of Laurent polynomials.
* `python3 -B checks/check_flow_plucker_resolution.py` passed. It checks
  all 328 feasible margins, and all excluded margins up to symmetry and a
  reduction by splitting an edge. It computes the Tor of the conormal ring
  and uses the two matrix groups and the six Plücker labels to deduce the
  minimal Betti characters. They agree in every degree and weight with the
  list of Gruson, Sam and Weyman cited in
  [one_vertex_resolution.md, §7](one_vertex_resolution.md#7-deriving-the-minimal-betti-characters-from-the-flows).
  With the two linear equations, the 14,016 generators give the same
  shifted Euler polynomial, with 865 terms, as the 26,732 projected flows.
* The two research notes were checked locally with `source_math` in
  `scripts/check_markdown_math.py`, links and local Git references were
  checked, and `git diff --check` passed.

No Lean file or admission changed. The resolution and the general ambient
theorem were written results. The Lean comparison still required
`MacdonaldFlow.ClearedWordIdentity` and `MacdonaldFlow.StripShiftIdentity`
as in §2. A targeted `lake env lean --stdin` run with
`StanleyConj.UnionFKTheorem` and the definition of `#sorry_deps` from
`tools/SorryDeps.lean` passed. For
[`UnionCorr.unionMacAll`](../../../StanleyConj/UnionFKTheorem.lean),
`#print axioms` gave `propext`, `Classical.choice`, `Quot.sound` and
`sorryAx`. The `#sorry_deps` command found the two cited Haiman inputs
[`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`](../../../StanleyConj/UnionProcesiFreeOpen.lean)
and [`UnionCorr.haiman2001_theorem_2_monomial_fibre`](../../../StanleyConj/UnionFKHaimanCited.lean).

The general problem is to construct a complex for the larger block weights
and to include the change of frame. A first test is the square with two
intermediate vertices in
[ambient_theorem.md, §7](ambient_theorem.md#7-a-two-by-two-square-on-a-wall).
A regular section of the hook germ alone does not give a regular section of
its ordinary tangent cone in larger sizes. There is no claim of a toric
degeneration or of a minimal generator at each lattice point.

## 6. The flow resolution conjecture in Lean

Code commit `b5711f0f9b27079b1ff637b92a26a89582ea03f5` adds
[MacdonaldFlowResolution](../../../StanleyConj/MacdonaldFlowResolution.lean)
and [MacdonaldFlowCone](../../../StanleyConj/MacdonaldFlowCone.lean).
Import `StanleyConj.MacdonaldFlowCone`, which is also imported by
`StanleyConj.lean`.
[one_vertex_resolution.md, §9](one_vertex_resolution.md#9-the-flow-resolution-conjecture)
describes the quantifiers and the obstruction for individual flows. The
[tangent-cone checker](../../../checks/check_flow_tangent_cone.py) now
checks integrality before combining distinct direct masks or margins.

`MacdonaldFlow.SchurSupported` is ordinary Schur support. The two hypotheses
that the inputs are nonempty are separate.
[`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
and [`MacdonaldFlow.Cone.AmbientSpaceTheorem`](../../../StanleyConj/MacdonaldFlowCone.lean)
were open Lean propositions at this commit. The presentation uses the
refined equivariant quotient of the actual ideal of lowest forms and the
ambient character from (6) and (10) of the [ambient note](ambient_theorem.md).
The conjectured resolution has polynomial-linear maps, is exact in each
refined weight, and has direct slots acting by exterior shifts on lists of
generators. It has prescribed signed sums over fibres, where a fibre fixes
the direct mask and the two total margins. The grouping for several
intermediate vertices and the exterior condition are proposals of this
commit.

The main proved consequences are the following.

* [`MacdonaldFlow.FreeTerms.Resolution.kPoly_eq_sum`](../../../StanleyConj/MacdonaldFlowResolution.lean)
  and [`MacdonaldFlow.FreeTerms.Resolution.kEval_eq_sum`](../../../StanleyConj/MacdonaldFlowResolution.lean)
  compute the K-polynomial and its specialization from exactness.
* [`MacdonaldFlow.fibre_injective_one`](../../../StanleyConj/MacdonaldFlowCone.lean)
  proves that for one intermediate vertex the fibres distinguish the
  individual routings.
* [`MacdonaldFlow.Cone.RealizesWeights.integral_fibre`](../../../StanleyConj/MacdonaldFlowCone.lean)
  derives an integral Laurent polynomial in the torus variables from each
  fibre identity.
* [`MacdonaldFlow.Cone.ambientSpaceTheorem_of_flowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
  proves that the conjecture implies the ambient theorem. No Macdonald word
  comparison and no Haiman input enters this implication.

`lake build StanleyConj.MacdonaldFlowResolution`,
`lake build StanleyConj.MacdonaldFlowCone` and `lake build` passed.
`bash tools/check_layers.sh` reported zero offending imports.
`python3 -B scripts/sorry_report.py --strict` passed with the existing 17
admissions, 14 cited and 3 published with our part. The targeted audit
below reported only `propext`, `Classical.choice` and `Quot.sound`, with
empty admission lists, for all 13 theorems.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowCone/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Supported.size supported_iff_tableau_count endpointSum_eq_prefactor_mul fibre_injective_one FreeTerms.Resolution.hilb_eq_sum FreeTerms.Resolution.kPoly_eq_sum FreeTerms.Resolution.kEval_eq_sum Cone.Presentation.positive Cone.sum_fibreSum Cone.RealizesWeights.integral_fibre Cone.ambientIdentity_of_resolution Cone.AmbientIdentity.endpointSum_eq Cone.ambientSpaceTheorem_of_flowResolutionConjecture
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

`python3 -B checks/check_flow_tangent_cone.py --size 13` passed. For the
square there are 4,624 fibres over 85 pairs of through margins. Individual
paths have poles at $t=-q$, while every fibre passed exact integral
division in Laurent polynomials. The shape and endpoint checks of §§4–5
still passed. `python3 -B checks/check_flow_plucker_resolution.py` also
passed, including the comparison in 865 terms.

The next step was to construct lists of generators and differentials for
the square that satisfy the exterior and fibre conditions. The exact
division check alone establishes neither existence nor exactness of such a
complex. The written three-corner construction has not been implemented in
Lean.

**Later status.** `MacdonaldFlow.Cone.AmbientSpaceTheorem` is proved by
[`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean),
with the two cited Haiman inputs as its only transitive admissions.
[Stabilization, §§3–5](stabilization.md#3-realizing-the-lists-by-a-single-exact-complex)
gives a written proof of `MacdonaldFlow.Cone.FlowResolutionConjecture`
allowing identity pairs. An identity pair is a direct summand consisting
of two free generators of equal shift in adjacent homological degrees,
with the identity as differential. Section 7 records the Lean reduction.

## 7. Stabilization and integral fibres

Commit `aad9254bbc4b78bfc2425313741bbb5ccfc58ae2` proves a criterion for the
unmodified `MacdonaldFlow.Cone.FlowResolutionConjecture` of
[one_vertex_resolution.md, §9](one_vertex_resolution.md#9-the-flow-resolution-conjecture).
The conjecture asks, for every supported triple with nonempty inputs, for a
resolution of the actual union tangent cone with the specified exterior
shifts.

The [written proof](stabilization.md) proves this statement from the written
ambient and free diagram formulas and gives the argument for ordinary
graded resolutions. It lists the assumptions and their sources in
[§§4–5 there](stabilization.md#4-integral-fibres-from-the-free-diagram-formula).
The Lean proof is conditional. The six new modules are imported through
`StanleyConj.MacdonaldFlowDiagramCriterion` in `StanleyConj.lean`.

* [MacdonaldFlowStabilization](../../../StanleyConj/MacdonaldFlowStabilization.lean)
  proves [`MacdonaldFlow.FreeTerms.Pair.resolution`](../../../StanleyConj/MacdonaldFlowStabilization.lean)
  and [`MacdonaldFlow.FreeTerms.prescribe_profiles`](../../../StanleyConj/MacdonaldFlowStabilization.lean)
  by adjoining identity pairs.
* [MacdonaldFlowSaturation](../../../StanleyConj/MacdonaldFlowSaturation.lean)
  proves [`MacdonaldFlow.Cone.exists_saturated`](../../../StanleyConj/MacdonaldFlowSaturation.lean).
  The exceptional fibre has the empty mask, and no other mask is feasible
  at its through margins.
* [MacdonaldFlowReduction](../../../StanleyConj/MacdonaldFlowReduction.lean)
  proves [`MacdonaldFlow.Cone.flowResolutionConjecture_iff`](../../../StanleyConj/MacdonaldFlowReduction.lean)
  using one multiset for each pair of through margins. The total character
  determines the exceptional fibre.
* [MacdonaldFlowRouting](../../../StanleyConj/MacdonaldFlowRouting.lean)
  proves [`MacdonaldFlow.Cone.fibreSum_eq_routingSum`](../../../StanleyConj/MacdonaldFlowRouting.lean)
  by erasing and restoring feasible masks.
* [MacdonaldFlowCriterion](../../../StanleyConj/MacdonaldFlowCriterion.lean)
  proves [`MacdonaldFlow.Cone.hasFlowResolution_iff_integralFibres`](../../../StanleyConj/MacdonaldFlowCriterion.lean)
  and [`MacdonaldFlow.Cone.flowResolutionConjecture_iff_integralFibres`](../../../StanleyConj/MacdonaldFlowCriterion.lean).
  In the specified ambient presentation, a flow resolution exists exactly
  when the ambient identity holds, an ordinary graded resolution exists and
  the fibre sums are integral Laurent polynomials.
* [MacdonaldFlowDiagramCriterion](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
  proves [`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
  from three propositions then open in `MacdonaldFlow.Cone`:
  `AmbientSpaceTheorem`, `GradedResolutionTheorem` and
  `FreeDiagramFormula`. Given the last two,
  [`MacdonaldFlow.Cone.flowResolutionConjecture_iff_ambientSpaceTheorem`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
  proves that the conjecture is equivalent to the first.

`lake build StanleyConj.MacdonaldFlowDiagramCriterion` and `lake build`
passed with the toolchain of the branch. The full build had 10,372 jobs.
`bash tools/check_layers.sh` reported zero offending imports.
`python3 -B scripts/sorry_report.py --strict` reported the existing 17
direct admissions, 14 cited and three published with our part. The
targeted check below found no transitive admissions for these 12
declarations and only `propext`, `Classical.choice` and `Quot.sound`.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowDiagramCriterion/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in FreeTerms.Pair.resolution FreeTerms.prescribe_profiles Cone.exists_saturated Cone.flowResolutionConjecture_iff Cone.fibreSum_eq_routingSum Cone.IntegralFibres.fibreExpansion Cone.hasFlowResolution_iff_integralFibres Cone.flowResolutionConjecture_iff_integralFibres Cone.FreeDiagramFormula.integralFibres Cone.AmbientSpaceTheorem.resolvedAmbient Cone.flowResolutionConjecture_of_freeDiagrams Cone.flowResolutionConjecture_iff_ambientSpaceTheorem
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

`python3 -B checks/check_flow_tangent_cone.py --size 13` checked 14,688 skew
pairs, including 2,890 with a square, and 78,890 capacities. For the square
of [ambient_theorem.md, §7](ambient_theorem.md#7-a-two-by-two-square-on-a-wall)
it checks all 4,624 fibres from 194,878 projected flows. The stabilization
adds 6,290,408 identity pairs to the Koszul resolution, which has 4,096
generators. The result has 4,096 + 2 · 6,290,408 = 12,584,912 free
generators. The lower bound from the sums of
absolute values of coefficients is 6,331,634 generators, including 41,226
at the saturated fibre. The minimal Koszul resolution has only 4,096
generators. This obstruction to minimality is a written deduction from the
exact computation; see
[stabilization.md, §6](stabilization.md#6-the-square-excludes-minimality).
`python3 -B checks/check_flow_plucker_resolution.py` passed, including the
comparison in 865 terms.

The next formal step on the combinatorial side was the comparison at fixed
margins in `bdd_kernel_flows.md` (`fd31fdf`), §1, Theorem 1, and in the note
`bdd_lattice_diagrams.md`, §1, Theorem 1, on the unpushed branch
`codex/bdd-circular-lattice` (commit `1a5ac5d`). The ambient comparison and
the general graded resolution theorem are independent proof targets. A
geometric strengthening would specify which labels a differential can
join. The present proof allows identity maps from the saturated fibre to
every other fibre.

**Later status.** `AmbientSpaceTheorem` is proved (§6, Later status).
`GradedResolutionTheorem` and `FreeDiagramFormula` remain explicit
hypotheses of `MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`.

## 8. Lattice flags and the union cone

Commit `6eef56ec4342095d0b02642eb926005c8f5bdd7e` adds
[the lattice flag argument](lattice_flags.md),
[checks/check_flow_lattice_flags.py](../../../checks/check_flow_lattice_flags.py) and shared
templates in [checks/check_flow_tangent_cone.py](../../../checks/check_flow_tangent_cone.py).
For each elementary word, the incidence bundle and its critical equations
recover the signed flow character. The bounds on homology at the origin
and the two wall products are in §§3–4 of that note. Sections 5–6 identify
a Koszul model for the first input determined by the occupied rows and the
overlaps of successive columns. The argument uses the written ambient
theorem and smoothness in this family. It does not prove a comparison of
complexes for an arbitrary supported triple.

`python3 -B checks/check_flow_lattice_flags.py --size 13` passed for 14,316 skew
pairs, including 2,609 of capacity at least two and 1,881 with nonempty G,
where G is the set of weights defined in §6 of the note. The comparison
for the square includes all 85 polynomials at fixed through margins from
194,878 projected flows. These are written arguments and exact
computations, without Lean proofs.

## 9. The Plücker resolution of Gr(3,6)

This stage integrates the separate effort on `codex/gr36-resolution` up to
`97d93b780980871066659e39eab6bb644176479e`. The
[record of that effort](plucker_resolution_record.md) gives the original
module names and checks on that branch. In this checkout the modules that
use `UnionCorr.S6`, and the final selection proof, have the prefix
`S6Gr36`. The general algebra keeps the prefix `Gr36`. The following
commits are on `codex/macdonald-flow-polytope`.

* `c5d12831c2d06b27c1d3adc3d408d8c4d3c02aa4` adds homogeneous division,
  lifting, the two lists of leads of pairs and the numerical consequences
  of the minors at the origin. Import `StanleyConj.Gr36LeadingTerms` for
  [`Gr36.Schreyer.IsGroebnerBasis.lift_pair`](../../../StanleyConj/Gr36Lift.lean)
  and [`Gr36.LengthTen.InsideLe.nine_steps`](../../../StanleyConj/Gr36LeadingTerms.lean).
  Import `StanleyConj.Gr36Minors` for
  [`Gr36.Betti.grusonSamWeyman2013_sec_6_3_of_minors`](../../../StanleyConj/Gr36Minors.lean).
  This last implication requires the sizes of the raw terms, the minors at
  the origin, and the signed character with its bounds on the strands.
* `ea63b83eb25808fb99208990151886d50993d6d9` adds the umbrella imports.
  Import `StanleyConj.S6Gr36ConeResolution` for
  [`Gr36.cone_free_resolution`](../../../StanleyConj/S6Gr36ConeResolution.lean),
  which proves without hypotheses that the coordinate ring of the cone over
  Gr(3,6) has a free resolution of length at most ten, graded by the six
  label counts. Import `StanleyConj.S6Gr36Selection` for
  [`Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`](../../../StanleyConj/S6Gr36Selection.lean).
  It proves that the explicit data
  [`Gr36.Resolution.Selection`](../../../StanleyConj/S6Gr36Selection.lean)
  imply the minimal resolution with the torus characters of Gruson, Sam
  and Weyman, [arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30).
  [`Gr36.Resolution.Characters.minimal`](../../../StanleyConj/S6Gr36Resolution.lean)
  removes the earlier hypothesis on the ranks at the origin, using the
  disjoint degrees of adjacent terms.
* `adb03f681fc8cfe255da75126386564806c0ebe4` adds
  [the proof and computation](plucker_resolution.md) and
  [checks/check_gr36_schreyer.py](../../../checks/check_gr36_schreyer.py).
  The command below checked all ten raw and minimal polynomial maps, 2,133
  disjoint pivot pairs, twenty minors, the two tables in small
  characteristic of Gruson, Sam and Weyman, Remark 6.11, and the exact
  agreement of all 1,432 pairs of homological degree and weight with the
  calculation from 26,732 projected flows. The dump path must be new on
  each run.

```sh
python3 -B checks/check_gr36_schreyer.py --flows --dump /private/tmp/gr36-selection.json
```

The full `lake build` passed with 10,389 jobs on the pinned Lean
4.34.0-rc2. The layer check reported zero offending imports.
`bash scripts/audit.sh` and `python3 -B scripts/sorry_report.py --strict`
passed with the existing 17 direct admissions, 14 cited and 3 published
with our part. The 25 declarations in the command below use only the
standard axioms and have no transitive admissions. The selection
hypothesis is explicit. The existing admissions are outside these proofs.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.S6Gr36ConeResolution\nimport StanleyConj.S6Gr36Selection/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Resolution.grusonSamWeyman2013_sec_6_3_of_selection Resolution.Selection.certificate Resolution.bijective_of_full_minor Resolution.shifts_disjoint Resolution.Characters.degree Resolution.Characters.minimal Cancellation.exists_normalized cone_free_resolution Short.inside_le Short.permuted_basis Short.InsideLe.nine_steps Short.first_pass Short.second_pass Short.third_bounded Schreyer.IsBasis.divide Schreyer.IsBasis.lift_pair Schreyer.IsBasis.lift_list Schreyer.IsBasis.freeSteps first_minimal quad_groebner Cancellation.Blocks.exact Cancellation.Blocks.graded Cancellation.Blocks.minimal Resolution.grusonSamWeyman2013_sec_6_3_of_certificate Betti.grusonSamWeyman2013_sec_6_3_of_minors
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

The remaining Lean proof must construct a `Gr36.Resolution.Selection`. The
order of generators in the bound of length ten differs from the order in
the computation. The proposed approach starts with the exported sparse
columns in the computed order, certifies the relations and the lists of
leads, and then verifies the choices of coordinates, the integral
determinants at the origin and the counts of retained generators by grade.
The dump is an exact computational witness and is not imported into Lean.
The general geometric question is how to compare the flag complex with the
actual cone when several flags contribute.
