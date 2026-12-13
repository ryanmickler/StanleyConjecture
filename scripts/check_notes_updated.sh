#!/usr/bin/env bash
# Notes check for pull requests (AGENTS.md, "Notes and the guide"): warns when a pull request
# adds, changes, moves or removes no file under notes/. Whether the notes need a change is the
# pull request's decision, so the check never fails on that account.
#
#   scripts/check_notes_updated.sh BASE [HEAD]
#
# BASE and HEAD are commits; HEAD defaults to the checked-out commit. The check compares HEAD with
# its merge base with BASE, so commits that reached BASE after the branch was created are not
# counted. CI passes the base and head commits of the pull request.
#
# Exit status 0 whether or not a file under notes/ changed, and 2 on a usage or Git error.
# In GitHub Actions the warning is also shown as an annotation and written to the job summary.

set -u
cd "$(dirname "$0")/.." || exit 2

if [ $# -lt 1 ] || [ $# -gt 2 ]; then
  echo "usage: scripts/check_notes_updated.sh BASE [HEAD]" >&2
  exit 2
fi
base=$1
head=${2:-HEAD}

report() {
  echo "$*"
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then echo "$*" >> "$GITHUB_STEP_SUMMARY"; fi
}

# --no-renames lists both paths of a moved file, so moving a note into or out of notes/ counts.
if ! changed=$(git diff --no-renames --name-only "$base...$head"); then
  echo "could not compare $base with $head" >&2
  exit 2
fi

notes=$(printf '%s\n' "$changed" | grep '^notes/' || true)
if [ -n "$notes" ]; then
  report "Notes changed in this pull request:"
  report '```'
  report "$notes"
  report '```'
  exit 0
fi

message="This pull request changes no file under notes/. If it changes a result, a proof, the \
progress of an effort, or a declaration or file that a note names, update the note. Otherwise \
say in the description why the notes need no change."
if [ "${GITHUB_ACTIONS:-}" = true ]; then
  echo "::warning title=No notes changed::$message"
fi
report "### Warning: no file under notes/ changed"
report ""
report "$message See AGENTS.md, \"Notes and the guide\"."
exit 0
