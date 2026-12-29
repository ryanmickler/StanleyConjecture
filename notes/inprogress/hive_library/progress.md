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

## Next steps

- **Stage 5 (`StanleyConj/HiveSaturation.lean` + `StanleyConj/HiveHorn.lean`):** Buch's hive proof
  of Knutson–Tao saturation and KTW rational hive-cone facet classification to discharge
  `UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn` in `StanleyConj/SmoothHornSupport.lean`.
