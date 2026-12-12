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

## Verification

Compare the GitHub rendering of the pushed commit with the source, then
review the changed pages in the browser. The script checks the TeX supplied
to GitHub's renderer. The browser check covers runtime errors and layout.
