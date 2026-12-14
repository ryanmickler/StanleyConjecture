# Documentation review

The topic branch is `codex/documentation-cleanup`, based on `main` at
`eabf200`. This effort owns the reader guides, project metadata, and docstrings
changed on this branch, the six illustrated examples in `docs/` and the Sage
checks in `checks/stanley_examples.py` and `checks/mickler_windows.py`.
The separate blueprint-fragment cleanup is in
[PR #14](https://github.com/ryanmickler/StanleyConjecture/pull/14).

## Completed

- Added the general integrality and rectangular results to the catalog and
  synchronized the source citations in the three generated data modules with
  their generators. Both generators reproduced their outputs byte for byte.
- Carried the reviewed README and acknowledgment forward, then checked the
  four requested status entries against the current proof snapshot.
- Corrected the documentation for the Macdonald chamber identities and the
  off-union vanishing argument. Updated the bibliography and proof-status
  entries in `formalization.yaml` against the cited versions and the Lean snapshot.
- Fixed two missing or incorrect citations in the generated admission report
  and prevented truncation inside Markdown links in its summary tables.
- Illustrated the hook cases, the six hooks for 8.5, the pivot, the Petersen
  sum, the 13-box window and the rectangular union. The README shows two
  examples after Status. The results catalog links all six to the guide.
- Expanded Examples 2.5 and 2.6 in [the geometry note](../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k)
  with the linear equations and the additive and multiplicative weights.
  This pass changes no Lean file or proof status.

## Verification

- The local and pinned Markdown references resolve at the checked revision.
  The three embedded Lean examples in the smoothness and F_K notes elaborate
  with Lean 4.33.1 and existing compiled dependencies.
- `scripts/audit.sh` and `tools/check_layers.sh` passed. Direct axiom checks for
  six additional results from the highlights found only the standard Lean axioms.
- The strict admission report replayed the warnings from main CI run
  `48954909878` with the two refreshed warnings for `UnionJackTheorem.lean`.
  All 19 names, statements, and classifications matched the CI artifact.
  All entries now have a citation.
- The metadata validates against the v0.4 schema. Sage reproduced the Jack
  counterexample with both weight-zero and weight-minus-one diagrams.

### Illustration checks on 12 December 2026

- Ran `sage -python -B checks/stanley_examples.py` with Lean 4.33.1 and the
  existing compiled modules on `LEAN_PATH`. The five Schur coefficients,
  normalized six-hook pairing, Macdonald and Jack pivot identities and
  rectangular exterior ratio all passed. At the all-zero row parameters
  and at `(1,0,1,1,0,1,0)`, the 26 terms from Lean agreed with both double
  Pieri and Jack orthogonality over the polynomial ring. These are finite
  checks. The general seven-parameter window identity remains open.
- Ran `sage -python -B checks/mickler_windows.py` with the same dependencies.
  All 21 row and 30 column examples with binary gaps and output size at
  most nine passed. The shared export retains its original default limit.
- Rendered the six SVGs and checked the graph edges, states and window cells
  against the Lean data. Checked the new local links, rendered the formulas
  with MathJax, and compared the README Status section byte for byte.

## Review handoff

The three changesets through `3ba5564` apply to `main` at `eabf200`. The
pre-submission fetch found no intervening changes. Comparing the ten Lean
files against that base after removing docstrings gave identical text.
The audit, layer check and `git diff --check origin/main...HEAD` passed.

The next step is PR review and CI. [PR #12](https://github.com/ryanmickler/StanleyConjecture/pull/12)
also inserts a contents entry and a section before the shifted Macdonald
results in `RESULTS.md`. When integrating the two branches, keep both the
canonical hook counts and the pairing and rectangle sections. PR #14
changes separate files under `blueprint/src/proofs/`.
