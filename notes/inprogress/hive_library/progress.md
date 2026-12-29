# Knutson–Tao hive and puzzle library — progress

## Objective

Build a general-layer Lean 4 library for Knutson–Tao hives and puzzles to discharge the three
remaining combinatorial admissions in `StanleyConj`:

1. `UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch`
   (`StanleyConj/SmoothHornDilation.lean`) — Fulton's conjecture.
2. `UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`
   (`StanleyConj/GenKTT.lean`) — King–Tollu–Toumazet essential-Horn factorization.
3. `UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn`
   (`StanleyConj/SmoothHornSupport.lean`) — Horn's conjecture.

## Alignment with `AFPublic`

Because the repository pins Lean `v4.34.0-rc2` for `AxiomMath/Stacks` and
`AxiomMath/EnumerativeCombinatorics`, it cannot import
[PerAlexandersson/AFPublic](https://github.com/PerAlexandersson/AFPublic) (Lean `v4.36.0`,
Apache-2.0) directly yet. To make a future migration straightforward, our triangular-grid layer
mirrors `AFPublic` at commit `800f2b8c52c648518e0e57128f889b6c8516ffdf`:

- `StanleyConj/TriGridDefs.lean` mirrors `AFPublic.Shared.Combinatorics.TriangularGrid.{Defs,Basic}`
  (`Vtx`, `u`, `slack`, `Tri`, `Inner`, `RhombIn`, `IsHive`, `Flat`, `Dart`, `ClosedWalk`,
  `edgeNorm`, and the core `ZMod 6` and hexagon flatness identities).
- `StanleyConj/HiveLR.lean` uses the same zero-extension convention off `Tri n` as
  `SkewGT.hiveHeight` (`HiveChart.lean`), mirrors `SkewGT.natCast_smul_lrPolytope` (`Polytope.lean`)
  and `LittlewoodRichardson.lrRank` (`StretchDefs.lean`), and isolates the `StanleyConj`
  `lrCoeff μ ν lam` argument-order convention in one adapter file.

## Stage 1 (completed on `devin/hive-stage1`)

Added two admission-free general-layer modules and wired them into `StanleyConj.lean`:

- **`StanleyConj/TriGridDefs.lean`:** mirrored `TriGrid` definitions and identities, plus
  polymorphic `IsHiveOver` / `IsIntHive`, three-direction characterization `isHiveOver_iff_three`,
  explicit coordinate formulas `rhombIn_{zero,one,two}_iff` and `slack_{zero,one,two}_apply`,
  linearity/scaling lemmas, and `triFinset`.
- **`StanleyConj/HiveLR.lean`:** `HasBoundary`, `IntHive`, `RatHive`, `ratHiveSet`, `lrRank`;
  the double prefix-sum bijection `lrArrayEquivIntHive` with `EnumerativeCombinatorics.IsLRArray`
  (giving `lrCoeff_eq_card_intHive`, `finite_intHive`, `lrCoeff_pos_iff_nonempty_intHive`, and
  `lrCoeff_eq_one_iff_unique_intHive` with no size-equality hypothesis); hive addition
  `intHive_add`, integer scaling `intHive_nsmul`, rational dilation `natCast_smul_ratHiveSet`, and
  `nonempty_ratHive_of_stretch_pos`.

### Verification (Stage 1)

- `lake build StanleyConj.TriGridDefs` and `lake build StanleyConj.HiveLR`: passed with zero warnings.
- `lake build`: passed (`11,911` jobs).
- `tools/check_layers.sh`: passed (`family files: 225, general files: 1536, offending imports: 0`).
- `scripts/audit.sh`: passed (`0` user-declared axioms, `0` local paths, `15` existing `sorry` occurrences).
- `python3 scripts/sorry_report.py --strict`: passed (`15` declarations: `14` cited, `1` published with our part, `0` ours, `0` unclassified).
- `#print axioms` on `TriGrid.{slack_add_slack_hexagon, Flat.hexagon, isHiveOver_iff_three}` and
  `Hive.{lrArrayEquivIntHive, lrCoeff_eq_card_intHive, lrCoeff_pos_iff_nonempty_intHive, lrCoeff_eq_one_iff_unique_intHive, intHive_add, intHive_nsmul, natCast_smul_ratHiveSet, nonempty_ratHive_of_stretch_pos}`:
  all depend only on `[propext, Classical.choice, Quot.sound]`.
- Direct kernel replay (`REPLAY_MODULE=... lake env lean scripts/Replay.lean`): passed for
  `StanleyConj.TriGridDefs`, `StanleyConj.HiveLR`, and umbrella `StanleyConj`.
- `lake env lean scripts/Highlights.lean | diff -u scripts/highlights.expected -`: empty diff.

## Stage 2 (completed on `devin/hive-stage1`, commit `ac4c10b1`)

Added KTW puzzle definitions and the puzzle–hive bijection:

- **`StanleyConj/HivePuzzleDefs.lean`:** `PuzzleLabel`, `Puzzle`, `IsPuzzleOver`, `IsHornPart`,
  `hornPart` (definitionally equal to `UnionCorr.KTT.hornPart`), the rhombus-slack Horn identity,
  `flat_of_puzzle_tight`, and `ConvexHive`.
- **`StanleyConj/HivePuzzleBijection.lean`:** `pi1` contraction, discrete Green theorem, `InRegion`
  Legendre bijection, `lrCoeff_hornPart_eq_card_puzzle`, and the forward Horn inequality theorem.

## Stage 3 (completed on `devin/hive-stage1`, commit `f56d186b`)

Added puzzle rigidity and proved Fulton's conjecture (`knutson_tao_woodward2004_sec_6_1_stretch`):

- **`StanleyConj/HiveRigidity.lean`:** gentle loops, puzzle rigidity (`Rigid`), uniqueness of rigid
  puzzles, and absence of gentle loops for essential Horn puzzles.
- **`StanleyConj/HiveFulton.lean`:** KTW §6.1 dual-inflation proof of Fulton's conjecture,
  discharging `UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch` in
  `StanleyConj/SmoothHornDilation.lean`.

## Stage 4 (completed on `devin/hive-stage1`)

Added KTT essential-Horn factorization and proved
`UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`:

- **`StanleyConj/HiveKTT.lean`:** explicit corridor-deletion bijection
  `Hive.intHiveEquivProdOfEssentialHorn : IntHive (r + m) μ ν lam ≃ IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀`
  for a tight essential Horn triple `(I, J, K)`, using the unique rigid puzzle from
  `HiveRigidity.lean`, flat rhombus propagation across `1`- and `0`-regions, and vertex-rank
  reindexing; deduces `Hive.lrCoeff_eq_mul_of_essential_horn`.
- **`StanleyConj/GenKTT.lean`:** bridged `subRows` and `subRowsCompl` to `Hive.lrCoeff_eq_mul_of_essential_horn`,
  discharging `UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn` with
  no admissions.
- **`StanleyConj.lean`:** wired `import StanleyConj.HiveKTT`.

### Verification (Stage 4)

- `lake build StanleyConj.HiveKTT StanleyConj.GenKTT`: passed with zero warnings.
- `lake build`: passed (`11,916` jobs).
- `tools/check_layers.sh`: passed (`family files: 225, general files: 1541, offending imports: 0`).
- `scripts/audit.sh`: passed (`0` user-declared axioms, `0` local paths, `13` remaining `sorry` occurrences).
- `python3 scripts/sorry_report.py --strict`: passed (`13` declarations: `12` cited, `1` published with our part, `0` ours, `0` unclassified).
- `#print axioms` on `UnionCorr.KTT.king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn`,
  `Hive.intHiveEquivProdOfEssentialHorn`, and `Hive.lrCoeff_eq_mul_of_essential_horn`: all depend
  only on `[propext, Classical.choice, Quot.sound]`.
- Direct kernel replay (`REPLAY_MODULE=... lake env lean scripts/Replay.lean`): passed for
  `StanleyConj.HiveKTT` and `StanleyConj.GenKTT`.

## Stage 5 in progress on `devin/hive-stage1`

Codex took over the existing hive worktree from Devin on 28 December 2026.
The goal is to prove `UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn`
in `StanleyConj.SmoothHornSupport` with its statement unchanged. Work is
local. The branch has no PR.

### Completed and checked

- At `38b9a1fa`, Devin's `StanleyConj.HiveFlatspaces`,
  `StanleyConj.HiveBuchProp1` and `StanleyConj.HiveFarkas` are preserved
  as received. They prove the regular-boundary perturbation, the small
  flatspace criterion, rational Farkas lemmas and existence of a maximizing
  corner for a nonempty bounded rational system.
- At `1a48b645`, `StanleyConj.HiveHornIndex` defines the unchanged
  `UnionCorr.StanleySmooth.Horn.IndexPartition`. In that namespace,
  `IndexPartition.exists_finset` and `exists_indexPartition_of_finset`
  preserve the selected row sums in both directions.
  `horn_inequalities_iff_finset` compares the complete families of tests.
  `horn_inequalities_of_lrCoeff_pos` proves necessity in the convention
  of Fulton's equation (10), using `Hive.horn_inequality_of_lrCoeff_pos`.
  `StanleyConj.HivePuzzleBijection` now exposes `Hive.orderEmbOfFin_ge_val`.
  `StanleyConj.SmoothHornSupport` imports the new file.
- At `a2a4a5c0`, `StanleyConj.HiveIncidence` proves
  `Hive.exists_cut_of_injective_incidence` and
  `Hive.integral_of_injective_incidence`. These apply to any finite
  directed incidence system injective over the rationals. The
  [written argument for saturation](incidence.md) explains how to use
  the cut lemma and vary the boundary. The grid reduction is proved below.

### Checks on 28 December 2026

All three targeted builds passed.

```sh
lake build StanleyConj.HiveBuchProp1 StanleyConj.HiveFarkas
lake build StanleyConj.HiveHornIndex StanleyConj.SmoothHornSupport
lake build StanleyConj.HiveIncidence
```

Direct kernel replay with `REPLAY_MODULE=StanleyConj.M lake env lean -j1 scripts/Replay.lean`
passed with `M` set to each of `HiveFlatspaces`, `HiveBuchProp1`,
`HiveFarkas`, `HivePuzzleBijection`, `HiveHornIndex`, `SmoothHornSupport`
and `HiveIncidence`. For the four new index theorems, the exposed
enumeration lemma, both incidence theorems and the six inherited results
below, `#print axioms` gave only `propext`, `Classical.choice` and
`Quot.sound`. The command `#sorry_deps` from `tools/SorryDeps.lean`
gave empty lists.

- `Hive.smallFlatspaces_of_no_increasable`
- `Hive.isRegularBdry_add_smul_quadHive`
- `Hive.farkas_inhomog` and `Hive.farkas_homog`
- `Hive.lp_max_exists` and `Hive.lex_max_corner_exists`

`tools/check_layers.sh` found no offending imports. The initial full library build encountered overlapping rebuilds.

### Stage 5 grid and incidence columns

The AFPublic header in `TriGridDefs.lean` at `0865613b` matches lines 1–5
of both upstream triangular grid files, checked at the full commit above.
The targeted rebuild of `HiveBuchProp1`, `HiveHornIndex` and `HiveIncidence`
passed. An overlapping baseline full build reported missing object files.
Run the final build and strict report sequentially.

`lake build StanleyConj.HiveGrid` and
`lake build StanleyConj.HiveGridIncidence` passed. In `Hive.Grid`,
`integrate` constructs a variation with zero boundary from a closed
edge assignment with zero exterior increments. The identity `grad_slack`
uses the direction after the shared diagonal in cyclic order. The theorem
`column` gives the two signed endpoints for every retained interior edge.
For all three, `#print axioms` gave only the three standard axioms and
`#sorry_deps` returned empty lists. Next reconstruct the diagonal from
the two opposite-side equations and apply the cut at a maximizing corner.

At `acb498fe` the triangle and column results are committed.
`lake build StanleyConj.HiveGridRestore` passed.
`Hive.Grid.reconstruct` restores the two triangle equations when the
two perimeter balances add to zero. `Hive.Grid.injective` uses this
to rule out a kernel when the pattern determines the heights.
`Hive.Grid.whole_of_determines` applies `Hive.integral_of_injective_incidence`
and recovers the deleted increments and all heights for integral exterior
heights. It requires no inequality away from the fixed pattern.
The three results have only the standard axioms and no transitive
admissions by `#print axioms` and `#sorry_deps`. The corner and
varying-boundary proofs are next.

### Saturation proved

The reconstruction and cut application are at `bd3c8983`.
`lake build StanleyConj.HiveCorner` and
`lake build StanleyConj.HiveSaturation` passed.
`Hive.Grid.small_corner`, `Hive.Grid.integral_hive`,
`Hive.nonempty_intHive_of_ratHive` and `Hive.lrCoeff_pos_of_stretch_pos`
each use only `propext`, `Classical.choice` and `Quot.sound`, with
empty `#sorry_deps` lists. The [incidence proof](incidence.md) now
has Lean proofs in all four sections.

### Rational sufficiency next

Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor products II.
Puzzles determine facets of the Littlewood–Richardson cone*,
[arXiv:math/0107011v2, Theorem 2, p. 6 and Theorem 3, p. 12](https://arxiv.org/pdf/math/0107011v2),
give a valid inequality for each puzzle and a puzzle for each regular
facet of BDRY(n). Theorem 3 follows from their Lemmas 3 and 4. A
puzzle inequality can define a smaller face. Their boundary sum in
Theorem 2 selects 0. Our proved `Hive.puzzle_horn_slack_eq` selects
`.one` with positive bottom and left signs and a negative diagonal sign.

The proposed proof avoids a facet hypothesis. Maximize the common
lower bound of the slacks at fixed boundary. A negative optimum becomes
a regular hive after adding a positive multiple of `quadHive`. At its
small corner, either a zero-boundary variation increases every flat
slack or a directed cut gives a nonempty set of puzzle rhombi, all flat.
The former improves the optimum and the latter violates an original
boundary inequality. This step and the unchanged biconditional in
`SmoothHornSupport` are pending. The latter still has its original
published admission.

### The separating puzzle

Saturation is committed at `b38798a6`.
`lake build StanleyConj.HiveCut` and `lake build StanleyConj.HiveCutPuzzle`
passed. `Hive.Grid.variation_or_cut` and `Hive.Grid.Cut.exists_puzzle`
have only the three standard axioms and no transitive admissions.
The transfer relation permits a free edge in either direction and
a marked pair from minus to plus. If every plus also reaches its
minus, summing the witnesses and reconstructing gives slack at
least one on all flat rhombi. Otherwise the reachable set starting
at a separated plus gives a puzzle. Its rhombi form a nonempty
subset of the marked pattern. Next apply this to the least feasible
quadratic perturbation.

### Rational Horn sufficiency proved

The cut alternative is committed at `67622ee2`. The builds
`lake build StanleyConj.HiveFeasibility` and `lake build StanleyConj.HiveHorn`
passed. For `Hive.Grid.least_shift`, `Hive.Grid.violating_puzzle`,
`Hive.exists_hive_of_horn` and `Hive.nonempty_ratHive_of_horn`,
`#print axioms` listed only the standard three and `#sorry_deps` was
empty. The [proof and source comparison](horn.md) explain how the
negative defect gives a proper subset test. The proof uses the rational
linear programming result and a directed cut, with no facet assumption.
The target biconditional and umbrella imports are being integrated
locally. The target statement up to `:= by` matches `7cf1bf54` byte for byte.

### Horn criterion proved

The rational argument is at `97bbed13`. The unchanged Horn declaration
in `StanleyConj.SmoothHornSupport` now has a proof in both directions.
The new modules are in the umbrella. All files are in the assigned worktree.
No remote operation is planned.

`lake build StanleyConj.SmoothHornSupport StanleyConj.SmoothHornDilation StanleyConj.GenKTT`
passed (10,001 jobs). The statement was compared byte for byte with
`7cf1bf54` through the start of the proof. With these imports,
`#print axioms` and `#sorry_deps` gave the standard three axioms and
empty admission lists for all three target declarations listed above,
as well as `Hive.nonempty_intHive_of_ratHive`,
`Hive.lrCoeff_pos_of_stretch_pos` and `Hive.exists_hive_of_horn`.
The full build, strict inventory, layer checks, snapshot and replay
remain to be checked after the targeted builds.
