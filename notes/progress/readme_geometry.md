# The geometric approach in the README

On `codex/readme-geometry` from `f6b453e`, this effort owns `README.md`
and this note. The [new section](../../HIGHLIGHTS.md#the-geometry-the-union-correspondence)
at `8eb593abf60a8790b86f1fa614911e67f1715835` explains how the symmetry
in [Mickler, *Hidden Structure*, Lemma 5.12](https://arxiv.org/pdf/2605.10608v1#page=33)
led to the search for a geometric action. The general construction uses
the union correspondence. The three-column example identifies the invariant
factor after the exterior and observer products have been removed.

## Scope and checks on 12 December 2026

- Compared the formulas with `UnionCorr.unionMacAll` in
  `StanleyConj.UnionFKTheorem` and `UnionCorr.unionJack` in
  `StanleyConj.TangentSpaceProof`. The [dependency snapshot](../../scripts/highlights.expected)
  lists three cited inputs for Macdonald and two admissions with local
  arguments for Jack. This branch introduces no Lean results.
- Checked `UnionCorr.Zeta.jackLink`, `UnionCorr.Zeta.PCat`,
  `UnionCorr.S6.pluckerGeometricWeyl` and
  `UnionCorr.WeylInv.pCat3WeylInvariance` against the linked modules.
  For the paper’s change of variables see Mickler’s unpublished
  `positivity_notes.md`, Propositions 14.2 and 15.1, local version of
  12 December 2026. Proposition 15.1 records a symbolic comparison.
- `git diff --check`, `bash scripts/audit.sh` and `bash tools/check_layers.sh`
  passed. Checked the 14 relative links, including all eight Lean targets.
  Trial merges with #28, #16 and #31 were clean.
- Ran `python3 scripts/check_markdown_math.py 8eb593a` using the checker
  from #16. GitHub preserved all 63 README expressions. Checked the new
  section in GitHub Preview after correcting the cone subscript and two
  product signs. The 208 diagnostics in 19 other files match the baseline.

No documentation blocker remains. Next steps are PR review and CI.
