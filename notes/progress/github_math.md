# GitHub math rendering

[PR #16](https://github.com/ryanmickler/StanleyConjecture/pull/16)
on `codex/github-math` now targets `main` after the merge of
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

## Integration with main

The merge with `a81c246` keeps the README from `main`. The Petersen formula
now appears in [the highlights](../../HIGHLIGHTS.md#micklers-26-term-petersen-sum),
where the math fence preserves its set braces. The new sum and transpose
equations in the diagram construction were missing from GitHub’s math
output on `main`. Inside the expandable section GitHub showed raw TeX
with dollar delimiters at `3cffb7b` and code blocks with math fences at
`e37626d`. The recursion now appears under its own heading. GitHub Preview
at `e37626d` showed the braces in the Petersen formula and both displays
in the hook matrix cone section. The four geometry notes retain their
reviewed contents.

## Integration with the hook and shifted results

The merge through #29 keeps the six-hook identity from #20 with an
explicit multiplication dot between the two inputs. This avoids the
thin space that GitHub had changed into a comma. The normalization,
the first-order comparison, the shifted results and the proof links
remain in place. The two row relations still sit outside the expandable
section. At `284fafc`, GitHub stripped the escape from the number sign
in the shifted Laurent bound. A math fence protects that display too.

Check the pushed revision with `python3 scripts/check_markdown_math.py`.
The earlier run on `a81c246` also reported issues in 13 notes outside
the files changed here. The PR description records the current results.
