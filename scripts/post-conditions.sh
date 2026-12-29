#!/usr/bin/env bash
# Holds what `clarity post-conditions` suggests against the recorded calls that succeeded, by the chain's own rule: those of compare.sh,
# and those of fuzz.sh and corpus.sh if they are there. It fails if one would be refused.
# usage: post-conditions.sh [recorded file …]
set -euo pipefail
cd "$(dirname "$0")/.."
shopt -s nullglob
[ $# -gt 0 ] || set -- harness/out/*-[0-9]*.json harness/out/fuzz/*.json harness/out/real/*.json
LEAN_CPUS=${LEAN_CPUS:-10} scripts/lean.sh bash -c 'lake build --quiet replay || exit 1
  for f in "$@"; do rm -f "$f.paid"; done
  printf "%s\\n" "$@" | xargs -P ${LEAN_CPUS:-10} -I{} sh -c "timeout 300 .lake/build/bin/replay --post-conditions {} > {}.paid 2>&1; [ \$? -le 1 ] || echo replay: {} did not finish >> {}.paid"
  for f in "$@"; do cat "$f.paid"; done' post-conditions "$@" | awk -v files=$# '
  /^post-conditions: / { gsub(/[^0-9 ]/, " "); p += $1; w += $2; r += $3; t += $4; l += $5; n++; next }
  /^  with / { told[$2] = 1; paid[$2] = 1; next }
  /^  without / { paid[$2] = 1; next }
  /^  BAD|replay:|uncaught|error/ { print; broken = 1 }
  END {
    for (f in paid) { a++; if (f in told) b++ }
    printf "clarity post-conditions: %d calls pass, %d have no suggestion, %d would be refused; %d amounts are exact, %d higher than needed\n", p, w, r, t, l
    printf "%d functions paid something, and %d of them have a suggestion\n", a, b
    if (n != files) print "only " n " of " files " files were compared"
    exit broken || r || n != files || !p
  }'
