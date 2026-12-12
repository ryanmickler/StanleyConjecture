# Documentation review

The topic branch is `codex/documentation-cleanup`, based on `main` at
`eabf200`. This effort owns the reader guides, project metadata, and docstrings
changed on this branch. The separate blueprint-fragment cleanup is in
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

## Next step

The review is in local commits. Before submitting it, compare the branch
with current `main` and refresh any declaration line links moved by later proofs.
