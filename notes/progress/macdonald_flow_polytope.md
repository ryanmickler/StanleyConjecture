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

## Remaining work

The finite index set is noncomputable. The next step toward the pairing
identity is to partition the sum by its two margins and define the
word-dependent signed weights and endpoint factors. No pairing identity,
dimension formula or Ehrhart result is claimed. An optional build of
`EnumerativeCombinatorics.Polyhedral.EhrhartQuasipolynomial` failed in
`RationalSeries.MinimalRecurrence` at line 167 on the pinned toolchain.
The construction uses `EnumerativeCombinatorics.Definitions` and builds
independently of that module.
