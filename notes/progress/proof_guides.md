# Proof guides on the Lean documentation index

Branch `codex/proof-guides` starts at `a81c246`. The goal is to let readers
follow the core proofs from the Pages index without knowing a Lean name.
Commit `f75b405dba70e45f661fc245693918d319fd3125` owns
`scripts/docs_index.html`, `scripts/build_docs.py` and `docs/guides.css`.
It leaves the Lean library, proof snapshot, workflow and source illustrations
unchanged.

## What the index covers

The guides link the Jack and Macdonald statements of Stanley 8.5 to the
smoothness argument, the Jack limit and the canonical honeycomb rule. They
separate the hook case of 8.3 from general integrality and the Ben Dali–D’Adderio
polynomiality result from the open nonnegativity question. The geometry
section links both tangent-cone formulas and the conditional orbit rank
criterion. The examples include the five interactive honeycomb calculations.

The eight cited inputs for 8.5 and the nine admissions for the hook theorem
agree with [the checked report](../../scripts/highlights.expected). The
[highlights](../../HIGHLIGHTS.md) give their provenance. There are no new
Lean results or dependencies.

## Verification and handoff

On 12 December 2026, a local preview using the [Pages artifact from be754e7](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49009568987)
resolved all 45 declaration links. Headless Chrome checked the layout at
320, 390, 820, 1050 and 1440 pixels, including light and dark themes. Search
found `honeycomb_formula`. The hook theorem opened at its declaration and
linked to the source. The explorer displayed five examples and switched
between product and diagram labels. `scripts/audit.sh`,
`tools/check_layers.sh` and `git diff --check` passed.

For review, run the **Docs** workflow manually on this branch and inspect
`docs/index.html` in the extracted `github-pages` artifact. The manual run
does not publish. After merge, a push to `main` updates the live index.
When changing the guide, use `lean:` with the full declaration name and
`repo:` with a repository path. The build checks the declaration anchors
and files. Check the prose against the proof snapshot when dependencies change.
On a doc-gen4 upgrade, recheck the layout of the generated index.
