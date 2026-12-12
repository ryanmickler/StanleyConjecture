#!/bin/bash
# Layer check (rule of 8 December 2026: results for ν = (2, 1^k) live in separate files from
# results for general triples, and no general file imports a (2, 1^k) file).
#
# The (2, 1^k) files ("family files") are the files of StanleyConj/ whose names match
#   Zeta*.lean, KTT*.lean, S6*.lean, Hook21*.lean, UnionGerm.lean, UnionStair*.lean (including
#   UnionStaircase*.lean), UnionYn*.lean, UnionDetColon.lean, and Case2*.lean (the triple CASE2 =
#   ((3,2,1),(2,2);(4,3,2,1)), a second family, added on 9 December 2026).
# Every other file of StanleyConj/ is a general file. The root file StanleyConj.lean, which imports
# the whole library, is not checked.
#
# From the repository root, run tools/check_layers.sh.
# Exit status 0 when no general file imports a family file; otherwise the offending import lines
# are printed and the exit status is 1.

cd "$(dirname "$0")/.." || exit 2

is_family() {
  case "$1" in
    Zeta*|KTT*|S6*|Hook21*|UnionGerm|UnionStair*|UnionYn*|UnionDetColon|Case2*) return 0 ;;
    *) return 1 ;;
  esac
}

nfam=0
ngen=0
bad=0
for f in StanleyConj/*.lean; do
  name=$(basename "$f" .lean)
  if is_family "$name"; then
    nfam=$((nfam + 1))
    continue
  fi
  ngen=$((ngen + 1))
  while IFS= read -r line; do
    mod=${line#import StanleyConj.}
    mod=${mod%%[[:space:]]*}
    if is_family "$mod"; then
      echo "$f: $line"
      bad=$((bad + 1))
    fi
  done < <(grep -E '^import StanleyConj\.' "$f")
done

echo "family files: $nfam, general files: $ngen, offending imports: $bad"
if [ "$bad" -gt 0 ]; then
  exit 1
fi
exit 0
