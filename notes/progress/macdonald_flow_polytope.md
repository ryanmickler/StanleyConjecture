# Macdonald flow polytope

On 13 December 2026 the local-only branch `codex/macdonald-flow-polytope`
started at `7b6c069` on `codex/stanley-ec-integration`. It uses the existing
Lean 4.34.0-rc2 toolchain and Axiom Math EnumerativeCombinatorics at
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. No dependencies changed.

## Current comparison

At `1756f3f`, `MacdonaldFlow.macPair_eq_flowPairing` proves the
signed edge and block formula for every triple. At `0b76acc` both
wall restrictions apply without word hypotheses. At `39c70af`,
`MacdonaldFlow.Cone.triangle_exists` constructs the graded
presentation and compares the pairing, the lattice numerator
and the cone for nonempty inputs and every positive ordinary
Littlewood–Richardson multiplicity. The conditional reductions
below record earlier stages of this work. See the
[proof and dependency record](../inprogress/flow-geometry/triangle.md).

## Construction and scope

Import `StanleyConj.MacdonaldFlowCuts` at
`2bb52d0bcf01a41d2ae755026bc12a1823838a1f` for all four modules.
The same commit adds that import to `StanleyConj.lean`. The construction
follows *A bounded polytope for the Macdonald pairing and its precedents*,
`18994f9:notes/bdd_flow_precedents.md`, §1. For a triple in row notation,
$n$ counts columns of $\lambda/\nu$, $R:=\lvert\mu\rvert-\mu'_1$ and $s:=\mu'_2$.
The geometric claims hold for every choice of the three natural numbers.

- [IntegralCirculation](../../StanleyConj/IntegralCirculation.lean) proves
  `MacdonaldFlow.Network.isIntegralPolytope_box` for directed multigraphs
  with integer bounds. A cut isolates any purported fractional edge at an
  extreme point. Fixing the visible integer coordinates then gives
  `MacdonaldFlow.Network.mem_latticePoints_projection_iff`.
- [MacdonaldFlowPolytope](../../StanleyConj/MacdonaldFlowPolytope.lean)
  defines the graph and `MacdonaldFlow.triplePolytope`.
  `MacdonaldFlow.mem_box_iff` proves the bound $n^2s$ is redundant.
  `MacdonaldFlow.triplePolytope_integral` proves nonemptiness and
  `EnumerativeCombinatorics.IsIntegralPolytope`.
  `MacdonaldFlow.mem_latticePoints_iff` identifies the integer forward
  vectors admitting an integer return table. `MacdonaldFlow.latticeSum`
  sums a supplied weight once per vector.
- [MacdonaldReturnTable](../../StanleyConj/MacdonaldReturnTable.lean)
  proves `MacdonaldFlow.Table.exists_iff` by minimizing squared margin
  errors on a rectangular box with a common nonnegative capacity.
- [MacdonaldFlowCuts](../../StanleyConj/MacdonaldFlowCuts.lean) proves
  `MacdonaldFlow.mem_polytope_iff_cuts`,
  `MacdonaldFlow.mem_flows_iff_cuts` and
  `MacdonaldFlow.exists_integral_return_iff_cuts`. These give Proposition 1
  of *Checking the projected polytope and computing Macdonald pairings*,
  `99aefe1:notes/bdd_flow_examples.md`, §1. With forward nonnegativity,
  unit direct capacities and internal conservation, the remaining conditions
  for sink margins $r$ and source margins $c$ are exactly

  $$ \sum_{i\in I}r_i-\sum_{j\in J}c_j\le s\,\lvert I\rvert\,(n-\lvert J\rvert) $$

  for all sink subsets $I$ and source subsets $J$.

## Verification

`lake build` passed (10,341 jobs). `scripts/audit.sh`,
`tools/check_layers.sh` and `python3 scripts/sorry_report.py --strict`
passed. The repository's existing 17 admissions are unchanged.
For the declarations below, `#print axioms` reported only `propext`,
`Classical.choice` and `Quot.sound`. All 13 `#sorry_deps` lists were empty.
To repeat the checks with the command from `tools/SorryDeps.lean`, run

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

The two Lean indexing checks below gave `(2, 1, 1, 8)` for the parameters
and forward edge count in the first example of §2, and `(6, 26, 30)`
for the internal, forward and full edge counts at $(2,3,2)$.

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

## Signed sums, 13 December 2026

At `34e7fdee996abb85b8476839414d3be85c454681`, import
`StanleyConj.MacdonaldFlowClearing` for all the results below.
`StanleyConj.lean` imports that module. The branch remains local-only.

**Proved for every triple.** Given a family P satisfying
`SymFun.IsMacdonaldP macQ macT P`, the theorem
[`MacdonaldFlow.macPair_eq_pieri_latticeSum`](../../StanleyConj/MacdonaldFlowPieri.lean)
identifies the norm-cleared pairing with a sum over the projected lattice
points using `MacdonaldFlow.signedPieriWeight`. A horizontal strip chooses
a subset of the growing columns. Its step number and subset specify the
occupied diagonal direct edges. The fibre weight sums the Pieri products
of the chains giving that record. This weight depends on both endpoint
diagrams. The proof uses Macdonald, *Symmetric Functions and Hall
Polynomials*, 2nd ed. (1995), VI (6.19), pp. 338–339, and VI (6.24)(i),(iv),
pp. 340–341, already proved in the library.

**The edge and block formula is still conditional.** Its proposed weight
$W_\mu$ is independent of the endpoints at fixed n. For a nonempty input
with matched sizes and containment the right side is

$$ \frac{B}{A}\,C_{h,s}\sum_{F\in\mathcal P_{n,R,s}\cap\mathbb Z^{E}}W_\mu(F)\,Z^{r(F)}X^{c(F)}. $$

The Lean declaration `MacdonaldFlow.flowPairing` includes the remaining
size, containment and empty cases. The following results relate it to
the proved Pieri evaluation.

- [MacdonaldFlowInput](../../StanleyConj/MacdonaldFlowInput.lean)
  proves `MacdonaldFlow.input_expansion` by solving vertical Pieri at the
  actual first-column height. A nonleading output has a strictly taller
  first column and a weakly shorter second column. The resulting finite
  recursion gives the signed integral input as a sum of mixed words
  $e_{k-\lvert\kappa\rvert}g_\kappa$ for $k:=\lvert\mu\rvert$.
  This specializes the recursion in
  `8ee4644:notes/bdd_first_column.md`, §§1–2, (1)–(3).
- [MacdonaldFlowWeights](../../StanleyConj/MacdonaldFlowWeights.lean)
  defines `MacdonaldFlow.signedWeight` using the boundary, A, B, direct
  and block factors of `fd31fdf:notes/bdd_kernel_flows.md`, §1, (1).
  It defines the sorted physical nodes, reversed hooks and correction
  of `f8eca6e:notes/bdd_triple_kernel.md`, §2, (3)–(4).
  `MacdonaldFlow.sum_by_margins` groups the weights over forward fibres.
  `MacdonaldFlow.endpointSum_eq_sum_words` separates the word coefficients.
- [MacdonaldFlowEndpoint](../../StanleyConj/MacdonaldFlowEndpoint.lean)
  proves `MacdonaldFlow.path_cancellation` for every word with at most
  s blocks. The normalized factors cannot vanish below the height.
  The linear factors cannot vanish at or above the height. Shifts past
  the height give zero. This proves the cancellation in §5 of the
  triple kernel note, including overlapping columns.
- [MacdonaldFlowPairing](../../StanleyConj/MacdonaldFlowPairing.lean)
  proves `MacdonaldFlow.macPair_eq_endpointSum_overlap` for a nonempty
  input when two adjacent columns overlap in more than s rows. Both sides
  vanish independently. It states the two remaining word identities.
- [MacdonaldFlowClearing](../../StanleyConj/MacdonaldFlowClearing.lean)
  proves `MacdonaldFlow.clearedWordIdentity_empty` by summing all binary
  direct-edge choices and `MacdonaldFlow.comparisons_width` when some
  block is larger than n. The final conditional theorem is
  `MacdonaldFlow.macPair_eq_flowPairing_of_fittingWords`.

## Outstanding comparisons

The hypothesis `MacdonaldFlow.FittingWordComparisons` only concerns
nonzero input coefficients for matching, contained triples with nonempty
first input, no excess overlap and every block size at most n.

1. `MacdonaldFlow.ClearedWordIdentity` for nonempty fitting words must
   equate the edge and block sum with the finite shifted product.
   The next step is the one-block constant-term inversion of
   `fd31fdf:notes/bdd_kernel_flows.md`, §2, (3)–(4), followed by (5)
   and the projection support bound.
2. `MacdonaldFlow.StripShiftIdentity` must identify the residual shift
   sum with the Pieri products, including for the empty word.
   The remaining argument is the pairwise hook comparison and strip
   evaluation in `e8b6749:notes/bdd_shifts.md`, §§2–3.

Neither comparison is admitted. They are explicit propositions. A clean
axiom check on the conditional theorem proves the implication only.

## Signed sum verification

`lake build` passed (10,347 jobs). The layer and source audits passed.
`python3 scripts/sorry_report.py --strict` found the same 17 admissions,
14 cited and 3 published with our part. The 24 declarations below all
reported only `propext`, `Classical.choice` and `Quot.sound` and empty
`#sorry_deps` lists. The checks can be repeated with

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

## Other work

The finite index set is noncomputable. Dimension and Ehrhart results
remain outside these proofs. An optional build of
`EnumerativeCombinatorics.Polyhedral.EhrhartQuasipolynomial` failed in
`RationalSeries.MinimalRecurrence` at line 167 on the pinned toolchain.
The construction uses `EnumerativeCombinatorics.Definitions` and builds
independently of that module.

## Wall restrictions, 13 December 2026

All code below is local to `codex/macdonald-flow-polytope`. The goal is
to compute restrictions using one triangulation and to identify the
corresponding factors in the cleared finite operator on this polytope.
The source is *Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §§1–4, with the open faces of
`6a0db2d:notes/bdd_route_faces.md`, §1. To read the written proofs in
the same clone, run `git show b0e09dd:notes/bdd_route_walls.md` and
`git show 6a0db2d:notes/bdd_route_faces.md`. The manuscript reference
is Mickler, *Macdonald Littlewood-Richardson coefficients via congruences*,
`hidden_structure_2/wall_factorization_2.tex`, blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, § *Wall factorization via
triangulations*, `lem:starproj` and `thm:wallfacttri`. The extension
to route flows and both wall types uses the two local notes.

### Finite operator and the physical nodes

In the lattice diagram let $M_{ij}:=Z_i X_j$, $u:=t^{-1}$ and
$\beta:=q/t$. The double star $D_{ij}$ is the union of lattice row i
and column j with the pivot counted once. Let $N$ be the cleared sum
of operator words of length at most s, with arbitrary input coefficients.
For every $0\le p<s$, the following are exact equalities over
$\mathbb Q(q,t)$. The residual sums $U$ and $V$ keep track of the
selection of column j at each step.

$$ u^p M_{ij}=1\quad\Longrightarrow\quad N=\left(\prod_{e\in D_{ij}}\prod_{h=0}^p(1-u^h M_e/\beta)\right)U. $$

$$ u^p M_{ij}=\beta\quad\Longrightarrow\quad N=\left(\prod_{e\in D_{ij}}\prod_{h=p}^{s-1}(1-u^h M_e)\right)V. $$

Import [StanleyConj.MacdonaldFlowWalls](../../StanleyConj/MacdonaldFlowWalls.lean)
at `b8eb05a1725b6593aa70afd3a9c5f3b4377ee880`. The declarations
`MacdonaldFlow.Wall.pathSum_factorization` and
`MacdonaldFlow.Wall.numerator_factorization` give the cleared form of
§4, Theorem 5, (11)–(14). The proof uses
[MacdonaldWallFactors](../../StanleyConj/MacdonaldWallFactors.lean) for
the terminal product and
[MacdonaldWallWalk](../../StanleyConj/MacdonaldWallWalk.lean) for the
change at a single selection. The difference in the selection counts
of another column and j determines which interaction factors belong to
the forced product. The residual keeps the interactions on the deleted
board and a factor for each remaining column. The two specializations
`MacdonaldFlow.Wall.upper_factorization` and
`MacdonaldFlow.Wall.lower_factorization` give the displayed products.
`MacdonaldFlow.Wall.paired_vanishing` proves vanishing when a lower
wall on the same lattice row or column has level at most p.

The formulas apply to the finite expressions with Lean's field division
at arbitrary nodes. At a pole this assertion does not compute a limit
of an uncleared rational function. The sharpness statement about the
greatest common divisor in the independent Laurent variables following
(14) remains a written proof.

Import [StanleyConj.MacdonaldPhysicalWalls](../../StanleyConj/MacdonaldPhysicalWalls.lean)
at `18dba17519b5ee44f704ce040354c72f9920a737`.
For a contained pair, i and j index the increasing list of growing
physical columns. `MacdonaldFlow.Wall.physical_upper_iff` identifies
the upper wall with consecutive physical columns overlapping in
exactly $p+1$ rows. `MacdonaldFlow.Wall.physical_lower_iff` identifies
the lower wall with $i=j$ and skew height p.
`MacdonaldFlow.Wall.excessOverlap_iff_upper` places the excess-overlap
obstruction at levels $p\ge s$, in the endpoint correction.
`MacdonaldFlow.Wall.physical_window_ne` and
`MacdonaldFlow.Wall.physical_residual` prove the extracted product is
nonzero and allow division by it at the physical nodes. Neither the
endpoint prefactor nor the residual is asserted to be nonzero.

### Two applications with separate hypotheses

The operator result does not depend on either open word comparison.
The physical formulas use the endpoint prefactor defined in
[MacdonaldFlowWeights](../../StanleyConj/MacdonaldFlowWeights.lean).
It includes the hook ratio and the correction, both outside the
lattice window.

- `MacdonaldFlow.Wall.endpointSum_factorization` in
  `StanleyConj.MacdonaldFlowWalls` at `b8eb05a` factors the signed
  edge sum assuming `MacdonaldFlow.ClearedWordIdentity` on words with
  nonzero input coefficient. The empty word and oversized blocks have
  already been proved in `StanleyConj.MacdonaldFlowClearing`.
- Import [StanleyConj.MacdonaldPairingWalls](../../StanleyConj/MacdonaldPairingWalls.lean)
  at `6892477f78eb334d28b9ad2d5087a6daa518fe97`.
  `MacdonaldFlow.Wall.macPair_eq_numerator` and
  `MacdonaldFlow.Wall.macPair_factorization` use a Macdonald P family,
  a nonempty first input and `MacdonaldFlow.Wall.StripEvaluations`.
  This last hypothesis asks for `MacdonaldFlow.StripShiftIdentity`
  only on nonzero fitting words without excess overlap.
  `MacdonaldFlow.Wall.stripEvaluations_of_fittingWords` supplies it from
  the earlier comparisons for a matching contained triple. No edge
  comparison is needed for this implication.

### One integral triangulation

Import [StanleyConj.MacdonaldTwoPositionWalls](../../StanleyConj/MacdonaldTwoPositionWalls.lean)
at `5e3d915cdcb7768304c684c977d1b7350f6866b2` for the crossing,
joint and interpolation results. The integral input
`MacdonaldFlow.Wall.Cone.Tiling` is a downward-closed family of faces
with a unique nonnegative integral representative on the faces for
each generated point. This is the property of a unimodular triangulation
used in these proofs. The statements take this input explicitly.

- [MacdonaldOpenCones](../../StanleyConj/MacdonaldOpenCones.lean)
  proves `MacdonaldFlow.Wall.Cone.eval_identity` by finite differences
  on the indicators of open faces. At a multiplicative character avoiding
  the poles, a weighted identity of indicators gives an identity of
  finite products of geometric series. No analytic convergence is required.
  [MacdonaldStarProjection](../../StanleyConj/MacdonaldStarProjection.lean)
  proves `MacdonaldFlow.Wall.Cone.Tiling.star` in splitting coordinates.
  The projected star again has unique integral representatives.
- [MacdonaldCrossingWall](../../StanleyConj/MacdonaldCrossingWall.lean)
  proves `MacdonaldFlow.Wall.Board.crossing_wall` and
  `MacdonaldFlow.Wall.Board.forestStar_eq`. For a pivot whose row
  and column meet all opposite labels, the window coordinates are
  free. Their product times $\eta:=1-t/q$ is the restriction in
  §1, (1). [MacdonaldJointWall](../../StanleyConj/MacdonaldJointWall.lean)
  proves `MacdonaldFlow.Wall.Board.joint_wall` in two splitting
  coordinates. The extra crossing coordinate of character v has
  support weight one, giving $1/(1-v)$ in (3).
- Import [StanleyConj.MacdonaldDiagonalWall](../../StanleyConj/MacdonaldDiagonalWall.lean)
  at `6892477f78eb334d28b9ad2d5087a6daa518fe97` for (2).
  `MacdonaldFlow.Wall.Diagonal.diagonal_wall` assumes nonnegative
  projected rays satisfying one inequality on the two disjoint lists
  of margins, with the required singleton and paired generators in
  their range. `MacdonaldFlow.Wall.Diagonal.range_of_pairs` proves
  sufficiency of the inequality. `MacdonaldFlow.Wall.Diagonal.split_free`
  extracts the product on free coordinates and leaves the section
  sum for $\Gamma$. Its separate partial-fraction evaluation is open in Lean.
- [MacdonaldWallInterpolation](../../StanleyConj/MacdonaldWallInterpolation.lean)
  proves `MacdonaldFlow.Wall.Crossing.interpolation`.
  [MacdonaldBoardKernel](../../StanleyConj/MacdonaldBoardKernel.lean)
  proves `MacdonaldFlow.Wall.Crossing.crossingSum_eq` from one labelled
  board with the tiling, face coefficients and rectangle identities of
  `MacdonaldFlow.Wall.Crossing.Data`. The hypotheses specify nonzero
  values, distinct crossing monomials and avoidance of other poles.
  `MacdonaldFlow.Wall.Crossing.two_position` proves the two algebraic
  identities of §2, (6), assuming in addition that the square of the
  one-position scalar is the sum of the window weights.
  `MacdonaldFlow.Wall.Crossing.double_pole_cancel` proves the scalar
  cancellation using the joint correction. Identifying these expressions
  with the actual two operators for $e_2$ and $e_1^2$ still requires
  the input formulas of the route-face note, §4.

### The signed star on the forward graph

Import [StanleyConj.MacdonaldRouteSeries](../../StanleyConj/MacdonaldRouteSeries.lean)
at `2b81696c721d4a4c5b52cf5df6c70f17f2d707d9`. The graph here is
`MacdonaldFlow.Forward n R 0`, before adding direct or return edges.
For §3, Theorem 3, [MacdonaldRouteFibre](../../StanleyConj/MacdonaldRouteFibre.lean)
proves `MacdonaldFlow.Wall.Route.projection_iff`,
`MacdonaldFlow.Wall.Route.unique_base` and
`MacdonaldFlow.Wall.Route.fibre_iff`. On forgetting the amounts of
one route, conservation remains at the unvisited positions. The least
lift has a zero path amount, and all lifts add a nonnegative integer
multiple of the unit path to it.

For a fixed projected flow let $a_j$ be the signed term at translate j
and v the unit path character. `MacdonaldFlow.Wall.Route.clear_series`
proves the formal power series identity

$$ (1-vT)\sum_{j\ge0}a_j T^j=a_0+(a_1-va_0)T. $$

At $v=1$, evaluation of the cleared polynomial at $T=1$ gives $a_1$.
This uses the actual `MacdonaldFlow.wordWeight`, including zero weights.

Import [StanleyConj.MacdonaldRouteWall](../../StanleyConj/MacdonaldRouteWall.lean)
at `0b0eb6d4dcb7d8a2819fc10ceca19b97aa12cd47`.
[MacdonaldRouteStar](../../StanleyConj/MacdonaldRouteStar.lean) uses
`MacdonaldFlow.Wall.Route.Presentation`, which assumes a path generating
map for all conserved nonnegative integral flows with a designated unit
path. Each other generator uses the pivot's first edge at most once and has an
edge outside that path. Given these data and an integral tiling,
`MacdonaldFlow.Wall.Route.Presentation.star_tiling` proves that the
projected star tiles the exact image. A lift with first amount larger
than the total off-path flow forces the pivot into any representation.

`MacdonaldFlow.Wall.Route.Presentation.signed_star_wall` equates the
cleared coefficient above to the incident-face sum at that projection,
times the monomial of the first positive lift. This uses the unscaled
word of `fd31fdf:notes/bdd_kernel_flows.md`, §1, (1). Equation (9)
in the wall note uses a scaled word and divides by $\eta$.
`MacdonaldFlow.Wall.Route.Presentation.star_sum_eq` proves independence
of the resulting finite star sum at a projected character away from
other poles. No averaging is used. The construction of a path presentation
and a triangulation for every graph remains separate. Grouping coincident
poles after specialization, as in §3, Theorem 4, is still a written
argument. A single projected star can have poles at physical nodes.

### Next step

For the pairing, first prove the strip comparison from the hook ratios
in `e8b6749:notes/bdd_shifts.md`, §§2–3. This alone will remove the
extra hypothesis of `MacdonaldFlow.Wall.macPair_factorization`. For
the endpoint-independent edge sum the separate constant-term inversion
and support bound above are still required.

### Verification of the wall results

At `0b0eb6d4dcb7d8a2819fc10ceca19b97aa12cd47`, `lake build` passed
(10,364 jobs), as did `scripts/audit.sh`, `tools/check_layers.sh` and
`python3 scripts/sorry_report.py --strict`. The repository still has
17 direct admissions, 14 cited and 3 published with our part. None
occur in the dependencies of the 54 declarations below. The commands
`#print axioms` and `#sorry_deps` reported only `propext`,
`Classical.choice` and `Quot.sound` and empty admission lists.
This verifies the stated implications with their explicit hypotheses.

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

## The flow numerator and the tangent cone, 13 December 2026

The [written proof](../macdonald_flow_tangent_cone.md) and
[exact checker](../../tools/check_flow_tangent_cone.py) are in local
commit `b5692d7c7eb36a4d1c947be5ffea20a57a3f2792`. No Lean proof
or admission was added. The question is what the signed flow
polytope computes geometrically at the physical nodes.

For nonempty inputs with positive Littlewood–Richardson coefficient,
the cleared signed edge sum is the K-polynomial of the union tangent
cone in the ambient representation (6), times a monomial. By (4),
writing $k:=|\mu|$ and $a(\mu)$ for the sum of its arm lengths,

$$ \mathcal N_s(T)=q^{a(\mu)}t^{k(k+1)/2}K_{\mathcal V_s}(\mathrm{TC}_{T}). $$

The margin image is the weight polytope of the exterior algebra of
the direct-edge representation. The relation $xy^s\in I_\mu$
removes directions beyond capacity, and the change of frame accounts
for the quotient in (6). The proof uses the written edge formula in
`f8eca6e:notes/bdd_triple_kernel.md`, §2, and
`fd31fdf:notes/bdd_kernel_flows.md`, §1, together with the slice
in `98eda0f:notes/bdd_module.md`, §§3–6, and Claim K. The scope
of the Lean word comparisons above is unchanged.

`python3 -B tools/check_flow_tangent_cone.py --size 12` passed for
8,583 skew pairs and 43,464 capacities. The script verifies the
character identities and checks two Laurent polynomial equalities
by enumerating all projected flows. There are 26,732 points in
the three-corner Plücker example and 194,878 in the square example.
The separated-column check uses $q=2$ and $t=3$.

The next geometric question is to explain the internal and block
weights by a complex computing the Tor character. No degeneration
to a toric variety or basis indexed by flows has been constructed.

## A resolution for three corners, 13 December 2026

Local commit `879bab156c2b2c65d16d5414fc12c0aca404abd5` contains
the [written construction](../macdonald_flow_resolution.md), its
[checker](../../tools/check_flow_plucker_resolution.py) and the
[reviewed ambient argument](../macdonald_flow_tangent_cone.md).
The aim is a polytope model for the K-polynomial of the actual
union tangent cone. All work stays on `codex/macdonald-flow-polytope`.

The independent review upheld (4), (6) and (8) of the ambient
argument under the stated support hypothesis and the written inputs.
The revision spells out the closed embedding on the cone, the
$\beta$ twist on duals and the row direction. It uses the trace
identity to shorten the endpoint calculation and explains why the
Jack order is exact. The review did not reprove every input.

For one intermediate vertex the direct mask indexes graph Koszul
terms. Differential forms give the boundary support weights, and
two exact sequences give the constant correction. The cut
inequalities bound the support of Tor. For every $n\ge2$ this
resolves the circular complex of ranks 1 and $n-2$ and yields
the vertical-strip K-polynomial in (5) of the new note. At the
three corners $T=((2,1),(2,1);(3,2,1))$ we lift through the two
homogeneous Plücker pivots to a free resolution of the cone ring.
The two ambient linear equations have weights q and u.

* `python3 -B tools/check_flow_tangent_cone.py --size 13` passed
  for 14,688 skew pairs, including 2,890 with a square, and 78,890
  capacities, together with the Laurent examples.
* `python3 -B tools/check_flow_plucker_resolution.py` passed.
  It checks all 328 feasible margins and all excluded margins by
  symmetry and the split edge reduction, computes the conormal Tor,
  and uses the two matrix groups and the six Plücker labels to
  deduce the minimal Betti characters. They agree with the published
  list cited in §7 in every degree and weight. With the two linear
  equations the 14,016 generators give the same 865-term shifted
  Euler polynomial as the 26,732 forward points.
* Checked the two research notes locally with `source_math` in
  `scripts/check_markdown_math.py`, checked links and local Git
  references, and ran `git diff --check`.

No Lean file or admission changed. The new resolution and the
general ambient theorem are written results. The Lean comparison
still requires `MacdonaldFlow.ClearedWordIdentity` and
`MacdonaldFlow.StripShiftIdentity` as described above.
A targeted `lake env lean --stdin` run with `StanleyConj.UnionFKTheorem`
and the command definition from `tools/SorryDeps.lean` passed. For
`UnionCorr.unionMacAll`, `#print axioms` gave `propext`,
`Classical.choice`, `Quot.sound` and `sorryAx`. The `#sorry_deps`
command found two cited Haiman inputs,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`.

The general problem is to construct a complex for the larger block
weights and incorporate the change of frame. A first test is the
two-vertex square in §7 of the ambient note. The regular section of
the hook germ alone does not establish a regular section of its
ordinary tangent cone in larger sizes. There is no claim of a
toric degeneration or of a minimal generator at each lattice point.

## Lean formulation of the flow resolution conjecture, 13 December 2026

On `codex/macdonald-flow-polytope`, local code commit
`b5711f0f9b27079b1ff637b92a26a89582ea03f5` adds
[MacdonaldFlowResolution](../../StanleyConj/MacdonaldFlowResolution.lean)
and [MacdonaldFlowCone](../../StanleyConj/MacdonaldFlowCone.lean).
Import `StanleyConj.MacdonaldFlowCone`, also added to `StanleyConj.lean`.
The [resolution note, §9](../macdonald_flow_resolution.md) describes
the quantifiers and the obstruction for individual flows. The
[tangent-cone checker](../../tools/check_flow_tangent_cone.py) now
checks integrality before combining distinct direct masks or margins.

`MacdonaldFlow.Supported` is positivity of the ordinary Schur
coefficient. The two nonemptiness hypotheses are separate.
`MacdonaldFlow.Cone.FlowResolutionConjecture` and
`MacdonaldFlow.Cone.AmbientSpaceTheorem` are open Lean propositions.
The presentation uses the refined equivariant quotient of the actual
lowest-form ideal and the ambient character from (6) and (10)
of the [ambient note](../macdonald_flow_tangent_cone.md).
The resolution has polynomial-linear maps, exactness in each refined
weight, direct slots acting by exterior shifts on generator lists,
and prescribed signed sums over fibres. A fibre fixes the direct
mask and the two total margins. The higher-rank grouping and exterior
condition are proposed in this commit.

The principal proved consequences are

* `MacdonaldFlow.FreeTerms.Resolution.kPoly_eq_sum` and
  `MacdonaldFlow.FreeTerms.Resolution.kEval_eq_sum` compute the
  K-polynomial and its specialization from exactness.
* `MacdonaldFlow.fibre_injective_one` shows that the one-vertex
  fibres distinguish individual routings.
* `MacdonaldFlow.Cone.RealizesWeights.integral_fibre` derives
  an integral torus Laurent representative from each fibre identity.
* `MacdonaldFlow.Cone.ambientSpaceTheorem_of_flowResolutionConjecture`
  proves the implication under the stated conjecture. No Macdonald
  word comparisons or Haiman inputs enter the implication.

`lake build StanleyConj.MacdonaldFlowResolution`,
`lake build StanleyConj.MacdonaldFlowCone` and `lake build` passed.
`bash tools/check_layers.sh` reported zero offending imports.
`python3 -B scripts/sorry_report.py --strict` passed with the
existing 17 admissions, 14 cited and 3 published with our part.
The following targeted audit reported only `propext`, `Classical.choice`
and `Quot.sound`, with empty admission lists for all 13 theorems.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowCone/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Supported.size supported_iff_tableau_count endpointSum_eq_prefactor_mul fibre_injective_one FreeTerms.Resolution.hilb_eq_sum FreeTerms.Resolution.kPoly_eq_sum FreeTerms.Resolution.kEval_eq_sum Cone.Presentation.positive Cone.sum_fibreSum Cone.RealizesWeights.integral_fibre Cone.ambientIdentity_of_resolution Cone.AmbientIdentity.endpointSum_eq Cone.ambientSpaceTheorem_of_flowResolutionConjecture
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

`python3 -B tools/check_flow_tangent_cone.py --size 13` passed.
The square has 4,624 fibres over 85 pairs of through margins.
Individual paths have poles at $t=-q$, while every fibre passed
exact integral Laurent division. The earlier shape and endpoint
ranges above still pass. `python3 -B tools/check_flow_plucker_resolution.py`
also passed, including the 865-term comparison.

The next step is to construct generator lists and differentials
for the square that satisfy the stated exterior and fibre conditions.
The exact division check alone establishes neither existence nor
exactness of the complex. The written three-corner construction has
yet to be implemented in Lean.

## Stabilization and integral fibres, 13 December 2026

On the local-only branch `codex/macdonald-flow-polytope`,
commit `aad9254bbc4b78bfc2425313741bbb5ccfc58ae2` proves a
criterion for the unmodified `MacdonaldFlow.Cone.FlowResolutionConjecture`
of `b5711f0:notes/macdonald_flow_resolution.md`, §9. The goal
is a resolution of the actual union tangent cone with the
specified exterior shifts for every supported triple with
nonempty inputs.

The [proof](../macdonald_flow_stabilization.md) establishes the
statement from the written ambient and free diagram formulas
and gives the ordinary graded resolution argument. It includes
the assumptions and their sources in §§4–5. The Lean proof is
conditional. The six new modules are imported through
`StanleyConj.MacdonaldFlowDiagramCriterion` in `StanleyConj.lean`.

* `StanleyConj.MacdonaldFlowStabilization` proves
  `MacdonaldFlow.FreeTerms.Pair.resolution` and
  `MacdonaldFlow.FreeTerms.prescribe_profiles` by adjoining
  two-term identities with polynomial-linear differentials.
* `StanleyConj.MacdonaldFlowSaturation` proves
  `MacdonaldFlow.Cone.exists_saturated`. The exceptional fibre
  has an empty mask and no other feasible mask at its through margins.
* `StanleyConj.MacdonaldFlowReduction` proves
  `MacdonaldFlow.Cone.flowResolutionConjecture_iff` using one
  multiset for each pair of through margins. The total character
  determines the exceptional fibre.
* `StanleyConj.MacdonaldFlowRouting` proves
  `MacdonaldFlow.Cone.fibreSum_eq_routingSum` by erasing and
  restoring feasible masks.
* `StanleyConj.MacdonaldFlowCriterion` proves
  `MacdonaldFlow.Cone.hasFlowResolution_iff_integralFibres` and
  `MacdonaldFlow.Cone.flowResolutionConjecture_iff_integralFibres`.
  In the specified ambient presentation one needs the ambient
  identity, an ordinary graded resolution and integral Laurent
  fibre sums.
* `StanleyConj.MacdonaldFlowDiagramCriterion` proves
  `MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`
  with three open inputs in `MacdonaldFlow.Cone`. These are
  `AmbientSpaceTheorem`, `GradedResolutionTheorem` and
  `FreeDiagramFormula`. Given the last two,
  `MacdonaldFlow.Cone.flowResolutionConjecture_iff_ambientSpaceTheorem`
  proves equivalence with the first.

`lake build StanleyConj.MacdonaldFlowDiagramCriterion` and
`lake build` passed with the branch toolchain. The full build
had 10,372 jobs. `bash tools/check_layers.sh` reported zero
offending imports. `python3 -B scripts/sorry_report.py --strict`
reported the existing 17 direct admissions, 14 cited and three
published with our part. The targeted check below found no
transitive admissions for these 12 declarations and only
`propext`, `Classical.choice` and `Quot.sound`.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.MacdonaldFlowDiagramCriterion/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in FreeTerms.Pair.resolution FreeTerms.prescribe_profiles Cone.exists_saturated Cone.flowResolutionConjecture_iff Cone.fibreSum_eq_routingSum Cone.IntegralFibres.fibreExpansion Cone.hasFlowResolution_iff_integralFibres Cone.flowResolutionConjecture_iff_integralFibres Cone.FreeDiagramFormula.integralFibres Cone.AmbientSpaceTheorem.resolvedAmbient Cone.flowResolutionConjecture_of_freeDiagrams Cone.flowResolutionConjecture_iff_ambientSpaceTheorem
do
  printf '#print axioms MacdonaldFlow.%s\n#sorry_deps MacdonaldFlow.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

`python3 -B tools/check_flow_tangent_cone.py --size 13` checked
14,688 skew shapes, including 2,890 with squares, and 78,890
capacities. For the square of §6 it checks all 4,624 fibres from
194,878 projected flows. There are 6,290,408 added pairs and
12,584,912 free generators. The lower bound from the sum of
absolute coefficients is 6,331,634, including 41,226 at the
saturated fibre. The minimal Koszul resolution has only 4,096.
This obstruction is a written deduction from exact computation.
`python3 -B tools/check_flow_plucker_resolution.py` passed,
including the 865-term comparison.

The next formal step on the combinatorial side is the fixed-margin
comparison of `fd31fdf:notes/bdd_kernel_flows.md`, §1, Theorem 1,
and `1a5ac5d:notes/bdd_lattice_diagrams.md`, §1, Theorem 1.
The ambient comparison and the general graded resolution theorem
remain independent proof targets. A geometric strengthening would
specify which labels a differential can join. The current proof
allows identity maps from the saturated fibre to every other fibre.

## Lattice flags and the union cone

Local commit `6eef56ec4342095d0b02642eb926005c8f5bdd7e` adds
[the lattice flag argument](../macdonald_flow_jets.md),
`tools/check_flow_jets.py` and shared templates in
`tools/check_flow_tangent_cone.py`. For each elementary word the
incidence bundle and its critical equations recover the signed flow
character. The bounds on homology at the origin and the two wall
products are in §§3–4. Sections 5–6 identify a Koszul model for the
choice of first input determined by occupied rows and successive
column overlaps. The argument uses the written ambient theorem and
smoothness in this family. It does not prove a comparison of complexes
for an arbitrary supported triple.

`python3 -B tools/check_flow_jets.py --size 13` passed for 14,316
skew pairs, including 2,609 of capacity at least two and 1,881
with nonempty G as defined in §6. The square comparison includes
all 85 through-margin polynomials from 194,878 projected flows.
These are written arguments and exact computations.

## The three-corner example and the Plücker resolution

This work integrates the independent proof work on `codex/gr36-resolution`
through `97d93b780980871066659e39eab6bb644176479e`. See the
[subagent handoff](gr36_resolution.md) for the original module names and
checks on that branch. In this checkout the six modules depending on
`UnionCorr.S6` and the final selection proof have the `S6Gr36` prefix.
The general algebra stays under `Gr36`. The following changes are local
to `codex/macdonald-flow-polytope`.

* `c5d12831c2d06b27c1d3adc3d408d8c4d3c02aa4` adds homogeneous
  division, lifting, the two lists of pair leads and the numerical
  consequences of the residue minors. Import `StanleyConj.Gr36Frame`
  for `Gr36.Schreyer.IsBasis.lift_pair` and
  `Gr36.Short.InsideLe.nine_steps`. Import `StanleyConj.Gr36Minors`
  for `Gr36.Betti.grusonSamWeyman2013_sec_6_3_of_minors`. This last
  implication requires the raw sizes, residue minors and the signed
  character with its strand bounds.
* `ea63b83eb25808fb99208990151886d50993d6d9` adds the umbrella
  imports. Import `StanleyConj.S6Gr36ConeResolution` for
  `Gr36.cone_free_resolution`. The bound of ten on the length of a
  multigraded free resolution of the actual cone is unconditional.
  Import `StanleyConj.S6Gr36Selection` for
  `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_of_selection`.
  This proves the implication from `Gr36.Resolution.Selection` to
  the minimal resolution with the torus characters of Gruson, Sam and
  Weyman, [arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30).
  `Gr36.Resolution.Characters.minimal` removes the earlier residue
  rank hypothesis using the disjoint degrees of adjacent terms.
* `adb03f681fc8cfe255da75126386564806c0ebe4` adds
  [the proof and computation](../macdonald_flow_schreyer.md) and
  `tools/check_gr36_schreyer.py`. The command below checked all ten
  raw and minimal polynomial maps, 2,133 disjoint pivot pairs, twenty
  minors, the two small-characteristic tables in Remark 6.11 and
  the exact match of all 1,432 degree and weight pairs with the
  26,732-flow calculation. Use a fresh dump path on each run.

```sh
python3 -B tools/check_gr36_schreyer.py --flows --dump /private/tmp/gr36-selection.json
```

The full `lake build` passed with 10,389 jobs on the branch's pinned
Lean 4.34.0-rc2. The layer check passed with zero offending imports.
`bash scripts/audit.sh` and `python3 -B scripts/sorry_report.py --strict`
passed with the existing 17 direct admissions, 14 cited and 3 published
with our part. The 25 declarations checked below use only the standard
axioms and have no transitive admissions. The selection hypothesis
is explicit. The existing admissions are outside these proofs.

```sh
{ sed -e '1s/^import StanleyConj$/import StanleyConj.S6Gr36ConeResolution\nimport StanleyConj.S6Gr36Selection/' -e '/^-- congruences.tex/,$d' tools/SorryDeps.lean
for name in Resolution.grusonSamWeyman2013_sec_6_3_of_selection Resolution.Selection.certificate Resolution.bijective_of_full_minor Resolution.shifts_disjoint Resolution.Characters.degree Resolution.Characters.minimal Cancellation.exists_normalized cone_free_resolution Short.inside_le Short.permuted_basis Short.InsideLe.nine_steps Short.first_pass Short.second_pass Short.third_bounded Schreyer.IsBasis.divide Schreyer.IsBasis.lift_pair Schreyer.IsBasis.lift_list Schreyer.IsBasis.freeSteps first_minimal quad_groebner Cancellation.Blocks.exact Cancellation.Blocks.graded Cancellation.Blocks.minimal Resolution.grusonSamWeyman2013_sec_6_3_of_certificate Betti.grusonSamWeyman2013_sec_6_3_of_minors
do
  printf '#print axioms Gr36.%s\n#sorry_deps Gr36.%s\n' "$name" "$name"
done
} | lake env lean --stdin
```

The remaining Lean proof must construct `Gr36.Resolution.Selection`.
The generator order in the unconditional bound differs from the
computed order. Start with the exported sparse columns in the latter
order, certify the relations and lead lists, then verify the coordinate
choices, integral residue determinants and retained grade counts.
The dump is an exact computational witness, with no trusted import into
Lean. The general geometric question is still how to compare the flag
complex to the actual cone when several flags contribute.
