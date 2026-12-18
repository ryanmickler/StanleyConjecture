#!/usr/bin/env bash
# Decides whether CI must build the library for a pull request: prints `lean=true` when the pull
# request changes a file that the build, the sorry report, the highlights check or the kernel
# replay reads, and `lean=false` otherwise.
#
#   scripts/check_lean_changed.sh BASE [HEAD]
#
# BASE and HEAD are commits; HEAD defaults to the checked-out commit. The check compares HEAD with
# its merge base with BASE, as scripts/check_notes_updated.sh does, so commits that reached BASE
# after the branch was created are not counted: `main` built and checked them already.
#
# The files that count are every `.lean` file, the Lake configuration (`lakefile.toml`,
# `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`), the scripts that the build job runs
# on the compiled library (`scripts/sorry_report.py`, `scripts/highlights.expected`,
# `scripts/replay.py`) and the workflow itself. In GitHub Actions the result is also appended to
# `$GITHUB_OUTPUT`.
#
# Exit status 0 in both cases, and 2 on a usage or Git error.

set -u
cd "$(dirname "$0")/.." || exit 2

if [ $# -lt 1 ] || [ $# -gt 2 ]; then
  echo "usage: scripts/check_lean_changed.sh BASE [HEAD]" >&2
  exit 2
fi
base=$1
head=${2:-HEAD}

# --no-renames lists both paths of a moved file.
if ! changed=$(git diff --no-renames --name-only "$base...$head"); then
  echo "could not compare $base with $head" >&2
  exit 2
fi

pattern='\.lean$|^lakefile\.(toml|lean)$|^lake-manifest\.json$|^lean-toolchain$'
pattern+='|^scripts/(sorry_report\.py|highlights\.expected|replay\.py)$|^\.github/workflows/ci\.yml$'
matches=$(printf '%s\n' "$changed" | grep -E "$pattern" || true)

if [ -n "$matches" ]; then
  result=true
  echo "Files that need a build:"
  printf '%s\n' "$matches" | head -n 20
  count=$(printf '%s\n' "$matches" | wc -l | tr -d ' ')
  if [ "$count" -gt 20 ]; then echo "... and $((count - 20)) more"; fi
else
  result=false
  echo "No Lean source, Lake configuration, build-check script or workflow file changed."
fi

echo "lean=$result"
if [ -n "${GITHUB_OUTPUT:-}" ]; then echo "lean=$result" >> "$GITHUB_OUTPUT"; fi
exit 0
