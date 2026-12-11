#!/usr/bin/env bash
# Repository audit for the Lean sources in StanleyConj/.
#
#   scripts/audit.sh            print the inventory; exit 1 if the checks fail
#
# Checks that fail the audit:
#   * a user-declared `axiom` anywhere in StanleyConj/ or StanleyConj.lean;
#   * an absolute local path (`/Users/<name>/...`, `/home/<name>/...`) in any text file.
#
# Reported but not failing (this library keeps cited and in-progress results as `sorry`):
#   * the number of `sorry` per file, and the total;
#   * uses of `native_decide`, which adds the axiom `Lean.ofReduceBool` to whatever uses it.
#
# When run in GitHub Actions the report is also written to the job summary.

set -u
cd "$(dirname "$0")/.." || exit 2

sources=()
for p in StanleyConj StanleyConj.lean; do
  if [ -e "$p" ]; then sources+=("$p"); fi
done
status=0

# Print `file:line:text` for the lines of the Lean sources that match the Perl regex $1, after
# blanking block comments and docstrings (`/- ... -/`) and line comments (`-- ...`), so that
# prose mentioning `sorry` is not counted. Line numbers are preserved.
code_lines() {
  [ "${#sources[@]}" -gt 0 ] || return 0
  find "${sources[@]}" -name '*.lean' -print0 | sort -z | xargs -0 perl -0777 -e '
    my $pat = shift @ARGV;
    for my $f (@ARGV) {
      open(my $fh, "<", $f) or next;
      local $/;
      my $s = <$fh>;
      close $fh;
      $s =~ s{/-.*?-/}{ (my $m = $&) =~ s/[^\n]//g; $m }gse;
      $s =~ s{--[^\n]*}{}g;
      my $n = 0;
      for my $l (split /\n/, $s, -1) {
        $n++;
        print "$f:$n:$l\n" if $l =~ /$pat/;
      }
    }' "$1"
}

report() {
  echo "$*"
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then echo "$*" >> "$GITHUB_STEP_SUMMARY"; fi
}

axioms=$(code_lines '^\s*((private|protected|noncomputable|unsafe)\s+)*axiom\s')
if [ -n "$axioms" ]; then
  report "### FAIL: user-declared axioms"
  report '```'
  report "$axioms"
  report '```'
  status=1
else
  report "No user-declared axioms."
fi

# In a linked worktree, .git is a metadata file rather than a directory.
paths=$(grep -rnI -E '/(Users|home)/[A-Za-z0-9._-]+/' \
  --exclude=.git --exclude-dir=.git --exclude-dir=.lake --exclude-dir=local --exclude-dir=sorry-report --exclude=audit.sh . | cut -c1-200 || true)
if [ -n "$paths" ]; then
  report ""
  report "### FAIL: absolute local paths"
  report '```'
  report "$paths"
  report '```'
  status=1
else
  report "No absolute local paths."
fi

sorry_lines=$(code_lines '\bsorry\b')
total=$(printf '%s\n' "$sorry_lines" | grep -c . || true)
files=$(printf '%s\n' "$sorry_lines" | grep . | cut -d: -f1 | sort -u | wc -l | tr -d ' ')
report ""
report "### \`sorry\` inventory: $total occurrences in $files files"
if [ "$total" -gt 0 ]; then
  report ""
  report '```'
  report "$(printf '%s\n' "$sorry_lines" | grep . | cut -d: -f1 | sort | uniq -c | sort -rn)"
  report '```'
fi

nd=$(code_lines 'native_decide' | cut -d: -f1 | sort | uniq -c | sort -rn)
if [ -n "$nd" ]; then
  report ""
  report "### \`native_decide\` (adds \`Lean.ofReduceBool\`)"
  report '```'
  report "$nd"
  report '```'
fi

exit $status
