# Horizontal localization

Branch `codex/lr-horizontal-localization`, based on 57523df. The goal is
an independent geometric proof of the Littlewood–Richardson rule for
the union cone. The effort owns `StanleyConj/UnionHorizontal*.lean`,
the five research notes in `notes/skew_flag_lr/`, their `checks/lr_*.py`
scripts and this folder. See the [source and declaration map](../../skew_flag_lr/flag_pushforward.md#8-lean-proof-status).

## Completed

The nine modules imported by the umbrella prove the double cover
ideal equivalence, quotient splitting, disjoint splitting of flags,
doubled Euler calculation, projected dimension bound, absence of
expected-dimensional shared-support corrections, and the signed
coordinate-flag formula. `UnionCorr.Horizontal.flag_sum_eq_lrCoeff`
uses Pieri and Jacobi–Trudi. The cycle comparison is conditional on
the data of `UnionCorr.Horizontal.Pushforward`.

The separate verification `UnionCorr.Horizontal.restriction_eq_card`
uses the existing Jack comparison and the library tableau theorem.
Its two inherited admissions are the cited Haiman results listed in
the source note. No new admission is used.

## Verification

* `lake build StanleyConj.UnionHorizontalCover StanleyConj.UnionHorizontalDiagram StanleyConj.UnionHorizontalVerification`
  built all nine modules. `bash tools/check_layers.sh` found zero
  offending imports.
* `#print axioms` and the command from `tools/SorryDeps.lean` found
  no admissions for the deduction from pushforward data or the
  endpoint hypothesis. The verified endpoint and cone formula depend
  on Haiman Theorems 1 and 2 through `UnionCorr.unionJack`.
* `python3 -B checks/lr_flag_pushforward.py 6` passed for 1,110
  triples, 139 horizontal pairs and 210 axis pairs.

## Remaining work

Start with the disjoint product comparison on the union charts.
Use `Cover.removeOld_step` and the quotient splitting to identify
families with rank conditions. Prove compatibility with the refined
products, then construct the projected classes and the localization
maps required by `Pushforward`. The library's fixed-point formulas
alone do not construct these operations on Chow groups. To replace
the tableau theorem as well, formalize the ballot reflection of
[§4](../../skew_flag_lr/reflection.md#4-reflection-of-the-remaining-subspace).
