# Proof guides on the Lean documentation index

Branch `codex/proof-guides` starts at `a81c246`. The goal is to explain the
sequence of reductions in the core proofs and let readers open the relevant
Lean statements without knowing their names. This effort owns
`scripts/docs_index.html`, `scripts/build_docs.py` and `docs/guides.css`.
The generator integration is in `f75b405`. The narrative revision is in
`0707b67e0ada6dd662ec43aec99db754b245c7ea`. It removes both illustrations
from the index. Commit `c682927040013da3cac25f44bfa7a60112e1e74b` starts
with the Macdonald coefficient and uses monic Macdonald columns throughout the
Pieri calculation. The Lean sources, proof snapshot, workflow and original
figures are unchanged.

## Proof routes

- For Stanley 8.5, the K-theoretic comparison reduces factorization to
  smoothness. The [Horn induction](../stanley_8_5/smoothness_and_8_5.md) reduces
  isotropy at the origin to isotropy at split support and then to two
  smaller triples. Inversion fixes the hook counts and the Jack limit
  gives the same diagram. The rank calculation chooses the labels.
- For the hook family in 8.3, Macdonald VI (6.24)(iv) gives the two terms
  in the column product. `UnionCorr.Hook21Mac.cKM_eq` gives the Macdonald
  correction. The Jack limit agrees with `UnionCorr.Hook21.cK_eq`.
  Double Pieri isolates the vertical strips in
  at least three columns. The window and Schur complement reduce the
  remaining class to a matrix calculation. Slice dimensions, degeneration
  and specialization of lattice hooks give nonnegative coefficients.
- For general triples the index explains how Laurentness, regularity,
  divisibility in the normalized parameters and integrality enter different
  results. It distinguishes these results from the open nonnegativity claims.

The five cited inputs for 8.5, eight admissions for the independent Jack proof
and none for the combined hook proof agree
with [the checked report](../../scripts/highlights.expected).
The [highlights](../../HIGHLIGHTS.md) give their provenance.

## Verification and handoff

On 12 December 2026, installing the guide on the [artifact from a81c246](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49010267225)
resolved all 102 links to 101 Lean declarations, 11 page jumps and 15 repository
references across the index and standalone diagram explorer. Tests with a
missing declaration and an invalid anchor both failed as intended. Headless
Chrome checked widths of 320, 390, 820, 1050 and 1440 pixels, light and dark
themes, both expandable arguments, search, navigation and all five standalone
examples. `scripts/audit.sh`, `tools/check_layers.sh` and `git diff --check`
passed.

The next step is review of the mathematical reductions. A manual **Docs**
run on the branch stages a preview at `docs/index.html` in the extracted
`github-pages` artifact. A push to `main` after merge publishes the guides.
Use `lean:` with the full declaration name and `repo:` with a repository path
when editing the guide. The generator checks the declaration anchors and
files. Recheck the prose when proof dependencies change and the generated
index layout when upgrading doc-gen4.
