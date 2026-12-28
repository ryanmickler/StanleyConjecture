# Shifted strong Stanley conjecture

**12 December 2026.** Branch `codex/shifted-stanley-4-1`, based on
`4d19264` after [PR #26](https://github.com/ryanmickler/StanleyConjecture/pull/26).
The branch also includes [PR #20](https://github.com/ryanmickler/StanleyConjecture/pull/20) at `bea58f3`.
The goal was to prove [Alexandersson–Mickler, *New cases of the Strong Stanley
Conjecture*, v3, §4, Conjecture 4.1, p. 23](https://arxiv.org/pdf/2309.13870v3#page=23)
in the monic convention. The [proof note](../shifted_jack/shifted_strong_stanley.md)
updates §§1–4 of the written argument at `a953364`. The Schur deletion
now has a direct tableau bijection, and the geometric argument constructs
explicit chart vectors.

## Completed results and ownership

Each group builds on the preceding commits. Import
`StanleyConj.ShiftedStrongStanley` for all results.

- `be8a945acc65100bb92d2ae494b6bb22b5bf84ea` adds
  `ShiftedTableau`, `ShiftedCorner`, `ShiftedMolev` and `ShiftedSchurCut`.
  `ShiftedJack.Molev.shiftedLR` is an admission-free definition using the
  finite tableau formula in [Molev, v3, Corollary 3.3, (3.4), pp. 16–17](https://arxiv.org/pdf/0704.0065v3#page=16).
  Its interpretation as the shifted Schur coefficient uses that formula.
  There is no independent formal passage to the limit at parameter one.
  `ShiftedJack.Molev.defect` and `ShiftedJack.Molev.strict` give the
  size bound, unique common corner and simple difference.
  `ShiftedJack.Molev.deletion` and `ShiftedJack.Molev.strict_iff`
  give the defect-one deletion identity and positive-defect classification.
  Those four theorems use `ShiftedJack.Molev.molev_0704_0065v3_thm_2_1_double_lr`,
  which was admitted until 28 December 2026 and is now proved in
  `ShiftedMolevProof` and `ShiftedMolevRule`.
- `8e8a1b578136945bceaf4d5769140aee57e83264` adds
  `ShiftedNormalization`, `ShiftedOneBox`, `ShiftedDifference`,
  `ShiftedCutProjection`, `ShiftedDerivative`, `ShiftedCutPieri`,
  `ShiftedCutTransfer` and `ShiftedJackCut`. It exposes six lemmas and
  definitions from `JackWindow` and simplifies the degree arguments in
  `ShiftedJackTop` and `ShiftedJackMain`. `ShiftedJack.shiftedP_mul`
  proves the monic expansion using Lassalle's shift theorem. `ShiftedJack.pairing_eq_monic`
  needs no admissions. `ShiftedJack.Molev.repeated_denominator_counterexample`
  also uses only that theorem. `ShiftedJack.pairing_common_corner` proves equation (1)
  for any multiplicity at defect one with the same removable box in
  all shapes. Its only input is Lassalle's theorem, now proved in Lean. The
  same holds for the revised degree bound,
  `ShiftedJack.shiftedJ_mul` and `ShiftedJack.pairing_eq_jackPair`.
- `63de5bed674a3019f24bca27c475d30d4416fbe0` adds
  `ShiftedIncidence`, `ShiftedProbes`, `ShiftedCapacity`, `ShiftedAssignment`
  and `ShiftedStrongStanley`, together with the umbrella import and
  dependency snapshot. `ShiftedJack.Incidence.simultaneous` prescribes the
  effective hooks at any common addable site of an ordinary multiplicity-one
  triple, using the five geometric inputs below. The same diagram works
  for the Jack pairing and the Macdonald coefficient. The final theorem
  `ShiftedJack.alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley_holds`
  assumes an ordinary monic Jack family and shifted Schur multiplicity one.
  It gives exactly one factor per cell, with as many upper hooks as output
  cells and as many lower hooks as input cells. It uses the five inputs below.
- This effort also owns the proof note, `checks/shifted_schur.py`, and
  the corresponding entries in the README, catalog, highlights and project metadata.

## Published inputs

Five transitive admissions remain. They are the cited results of the proof of
ordinary Stanley 8.5, and the [ordinary proof
handoff](smoothness_clifford.md#remaining-admissions) gives their source
locations. There are no admitted local results.

- `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` gives flatness of the ordered chart.
- `UnionCorr.haiman2001_theorem_2_monomial_fibre` gives the fibre character.
- `UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn` gives the Horn criterion.
- `UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections` supplies sections and incidence evaluations.
- `UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch` gives positive stretching at multiplicity one.

The [comparison with Axiom Math](enumerative_combinatorics.md) proves simultaneous
transposition and the row-union bound. This reduces the shifted theorem's
published inputs from ten to eight. The [proof of Stacks 00TS](hook_proof_and_00ts.md)
reduces the count to seven. Proving `ShiftedJack.lassalle_math_0703487v2_sec_3_shift_top_part`
in [ShiftedJackLassalleProof.lean](../../StanleyConj/ShiftedJackLassalleProof.lean)
reduces the count to six. Proving `ShiftedJack.Molev.molev_0704_0065v3_thm_2_1_double_lr`
in [ShiftedMolevProof.lean](../../StanleyConj/ShiftedMolevProof.lean) and
[ShiftedMolevRule.lean](../../StanleyConj/ShiftedMolevRule.lean) reduces the
count to five. The [outline](../shifted_jack/bar_monomials_and_molev.md#2-molevs-rule)
of that proof is in a separate note. The following results now have no
admissions: `ShiftedJack.shiftedP_mul`, `ShiftedJack.pairing_common_corner`,
`ShiftedJack.shiftedJ_mul`, `ShiftedJack.pairing_eq_jackPair`,
`ShiftedJack.Molev.defect`, `ShiftedJack.Molev.strict`,
`ShiftedJack.Molev.deletion`, `ShiftedJack.Molev.strict_iff` and
`ShiftedJack.Molev.repeated_denominator_counterexample`.

## Verification and next step

- `lake build` passed all 9,328 jobs with Lean 4.33.1 on the proof branch before merging #20.
- `lake env leanchecker -v StanleyConj.ShiftedStrongStanley` passed. LeanChecker’s `replayFromImports` also rechecked all 20 changed proof modules sequentially after the build.
- `scripts/audit.sh`, `tools/check_layers.sh` and
  `python3 scripts/sorry_report.py --strict` passed. At the original check the library had
  23 direct admissions, 20 cited and three published with a local part.
- `#print axioms` and `#sorry_deps` from `tools/SorryDeps.lean` confirmed
  the dependencies at that commit. `lake env lean scripts/Highlights.lean`
  matched `scripts/highlights.expected`.
- `python3 -B checks/shifted_schur.py --max-output 10` verified 50,785
  ordered triples and 488,132 tableaux. The 721 common-corner deletions
  preserved the coefficient, and all 4,848 incidence equations increased
  rank in their respective triples.

The next step is review of the normalization, the bounded tableau
convention and the transposed weight bound. General shifted Laurent
positivity remains open.
