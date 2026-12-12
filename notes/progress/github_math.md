# GitHub math rendering

Branch `codex/github-math` starts at `8dc25dd` on
[PR #15](https://github.com/ryanmickler/StanleyConjecture/pull/15).
The goal is to preserve the mathematical notation when GitHub renders the
Markdown. This effort owns the formatting in the README, highlights, and
four geometry notes, the GitHub rule in `AGENTS.md` and the comparison
script `scripts/check_markdown_math.py`.

## Changes

The original browser review found 83 affected expressions across six pages.
GitHub changed spacing in 57, removed set braces in six and collapsed rows
in two. Ten expressions appeared as raw source and eight showed math errors.
The fixes protect inline TeX and use math fences for affected displays.
The short trace identity in a numbered list now appears inline. The
mathematical claims, Lean files and proof dependencies are unchanged.

## Verification on 12 December 2026

- The comparison script detected discrepancies in all six original guides
  against GitHub's HTML at `8dc25dd`. In the browser at `99eba71`, the Horn
  inequality lost its upper bound and a determinant failed to render. Spaces
  around the less-than signs fixed both. The script now checks for this case.
- `python3 scripts/check_markdown_math.py 7ae2272` matched all 772 expressions
  across eight files. At the same revision, the GitHub browser previews
  rendered all 699 inline expressions and 73 displays. The per-file TeX
  fingerprints matched the source, with no raw TeX or error messages.
  The three pivot rows, both rows of the tangent equations and the two
  matrix rows were visible. This check covered desktop layout.
- `scripts/audit.sh`, `tools/check_layers.sh` and `git diff --check` passed.
  The six guides retain the same link targets.

## Next step

Review and squash into `codex/documentation-cleanup` before merging PR #15
into `main`. The new checker uses the GitHub CLI and reads the pushed
revision. Browser review is still necessary for client-side rendering.
