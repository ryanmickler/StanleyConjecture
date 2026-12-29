# Horizontal localization

Branch `codex/lr-horizontal-localization`, based on 57523df. The goal is
an independent geometric proof of the Littlewood–Richardson rule for
the union cone. The effort owns `StanleyConj/UnionHorizontal*.lean`,
`StanleyConj/UnionBallot*.lean`,
the five research notes in `notes/skew_flag_lr/`, their `checks/lr_*.py`
scripts and this folder. See the [source and declaration map](../../skew_flag_lr/flag_pushforward.md#8-lean-proof-status).

## Completed

The horizontal modules imported by the umbrella prove the double cover
ideal equivalence, quotient splitting, disjoint splitting of flags,
doubled Euler calculation, projected dimension bound, absence of
expected-dimensional shared-support corrections, and the signed
coordinate-flag formula. `UnionCorr.Horizontal.flag_sum_eq_lrCoeff`
uses Pieri and Jacobi–Trudi. The cycle comparison is conditional on
the data of `UnionCorr.Horizontal.Pushforward`.

The separate verification `UnionCorr.Horizontal.restriction_eq_card`
uses the existing Jack comparison and our coordinate-flag theorem.
Its two inherited admissions are the cited Haiman results listed in
the source note. No new admission is used.

The classical LR goal is complete. The `UnionBallot*.lean` modules
prove `UnionCorr.Horizontal.Ballot.lrCoeff_eq_card_tableaux` by
reflection of coordinate flags. [Section 7](../../skew_flag_lr/reflection.md#7-lean-proof-on-coordinate-flags)
records the proof and checks. The remaining work below concerns
the separate geometric identification of the union restriction.

## Euler integral of the ballot locus

`StanleyConj/ComplexEuler.lean`, `StanleyConj/UnionBallotEuler.lean` and
`StanleyConj/UnionBallotEquations.lean` integrate the polynomial charts of
the ballot locus one coordinate at a time.
`UnionCorr.Horizontal.Ballot.chiC_eq_card_fixed` says that the integral is the
number of torus-fixed flags. It uses no admission.

`StanleyConj/CompactSupportEuler.lean` and `StanleyConj/UnionBallotComparison.lean`
compare the integral with compactly supported singular cohomology.
`UnionCorr.Horizontal.Ballot.chiC_eq_compactSupportChi` uses two cited admissions
from Joyce. [Section 8](../../skew_flag_lr/reflection.md#8-euler-integration-on-the-full-complex-ballot-locus)
proves on paper that the charts cover the flags of the note. This is not in Lean.

## Corrections to the notes, 29 December 2026

After a review of the pull request the notes credit the earlier proofs by
sign-reversing involutions and the earlier results on Hilbert schemes. The
comparison in [Pushforward, §3](../../skew_flag_lr/flag_pushforward.md#3-the-proper-pushforward-identity)
now bounds the common support before it compares multiplicities. The
[incidence note](../../skew_flag_lr/flag_incidence.md#the-framed-union)
proves the smooth lifting statement and derives the two Plücker charts, which
replaces citations of notes that are not in the repository. The Petersen
note corrects the statement about the torus action. The docstrings of the
sixteen modules cite the notes by date, credit the known cancellation and
state what `Pushforward` assumes. No Lean statement or proof changed.

## Verification

* `lake build StanleyConj.UnionHorizontalCover StanleyConj.UnionHorizontalDiagram StanleyConj.UnionHorizontalVerification`
  built the horizontal and ballot modules. `bash tools/check_layers.sh` found zero
  offending imports.
* `#print axioms` and the command from `tools/SorryDeps.lean` found
  no admissions for the deduction from pushforward data or the
  endpoint hypothesis. The verified endpoint and cone formula depend
  on Haiman Theorems 1 and 2 through `UnionCorr.unionJack`.
* `python3 -B checks/lr_flag_pushforward.py 6` passed for 1,110
  triples, 139 horizontal pairs and 210 axis pairs.

* `lake build` passed with 12,057 jobs including the orthogonal
  complement calculation. The strict report on the build log had
  no unclassified admissions. The Highlights snapshot matched.
* `python3 -B checks/lr_skew_flag_reflection.py 9` checked 295,344
  flags and 724 coordinate-prefix graph fibres over the field of
  two elements. The mixed-prefix exception agrees with the note.

## Remaining work

Start with the disjoint product comparison on the union charts.
Use `Cover.removeOld_step` and the quotient splitting to identify
families with rank conditions. Prove compatibility with the refined
products, then construct the projected classes and the localization
maps required by `Pushforward`. The library's fixed-point formulas
alone do not construct these operations on Chow groups.
