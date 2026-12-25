#!/usr/bin/env bash
# Compares what `clarity explore` says with calls recorded on the VM: those of compare.sh, and those of corpus.sh if they are there.
# It fails if one contradicts it.
# usage: explore.sh [recorded file …]
set -euo pipefail
cd "$(dirname "$0")/.."
shopt -s nullglob
[ $# -gt 0 ] || set -- harness/out/*-[0-9]*.json harness/out/fuzz/*.json harness/out/real/*.json
LEAN_CPUS=${LEAN_CPUS:-10} scripts/lean.sh bash -c 'lake build --quiet replay || exit 1
  for f in "$@"; do rm -f "$f.explored"; done
  printf "%s\\n" "$@" | xargs -P ${LEAN_CPUS:-10} -I{} sh -c "timeout 300 .lake/build/bin/replay --explore {} > {}.explored 2>&1; [ \$? -le 1 ] || echo replay: {} did not finish >> {}.explored"
  for f in "$@"; do cat "$f.explored"; done' explore "$@" | awk -v files=$# '
  /^explore: / { gsub(/[^0-9 ]/, " "); f += $1; c += $2; a += $3; u += $4; t += $5; b += $6; n++; next }
  /^  S[TNPM]/ { print; next }
  /replay:|uncaught|error/ { print; broken = 1 }
  END {
    printf "clarity explore: %d functions, %d of them complete; %d calls agree, %d depend on what is not followed, %d have a value of another type, %d contradict it\n", f, c, a, u, t, b
    if (n != files) print "only " n " of " files " files were compared"
    if (a < u) print "too few calls could be compared"
    exit broken || b || n != files || a < u
  }'
