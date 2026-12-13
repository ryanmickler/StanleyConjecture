# Macdonald flow polytope

On 13 December 2026 the local-only branch `codex/macdonald-flow-polytope`
started at `7b6c069` on `codex/stanley-ec-integration`. It uses the existing
Lean 4.34.0-rc2 toolchain and Axiom Math EnumerativeCombinatorics at
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. No dependencies changed.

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
