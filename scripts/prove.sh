#!/usr/bin/env bash
# Checks `clarity prove` on properties whose answers are known: one named invariant-true-… or test-true-… must not be called broken,
# and one named invariant-false-… or test-false-… must not be called proved. What it calls broken must be so on the VM.
set -euo pipefail
cd "$(dirname "$0")/.."
at=harness/out/prove-traps
rm -rf "$at"; mkdir -p "$at"
# first as it is used, then with nothing left out of the proof and more runs to contradict it
scripts/lean.sh bash -c 'lake build --quiet clarity || exit 1; at=$1
  clarity() { .lake/build/bin/clarity prove --json "$@"; [ $? -le 1 ]; }
  jobs=()
  for d in prove prove/limits prove/calls prove/calls/alone prove/calls/odd prove/helped; do
    out=$at/$(basename $d); mkdir -p $out
    clarity harness/$d/Clarinet.toml > $out/answers.json & jobs+=($!)
    clarity --runs 5000 harness/$d/Clarinet.toml > $out/all.json & jobs+=($!)
  done
  for j in "${jobs[@]}"; do wait $j || exit 1; done' _ "$at"
python3 -I - "$at" <<'PY'
import json, sys
bad = 0
for name, least in (("answers", {"proved": 47, "broken": 69}), ("all", {})):
    answers = [a for d in ("prove", "limits", "calls", "alone", "odd", "helped") for a in json.load(open(f"{sys.argv[1]}/{d}/{name}.json"))]
    said = {a["contract"].split(".")[1] + "." + a["property"]: a["answer"] for a in answers}
    wrong = [p for p, a in said.items() if (a, p.split("-")[1]) in (("proved", "false"), ("broken", "true"))]
    count = {a: sum(v == a for v in said.values()) for a in ("proved", "broken", "unknown")}
    print(f"clarity prove: {len(said)} properties, {count['proved']} proved, {count['broken']} broken, {count['unknown']} unknown; {len(wrong)} wrong")
    for p in wrong: print(f"  WRONG {p}: {said[p]}")
    bad |= bool(wrong) or not said
    for a, n in least.items():
        if count[a] < n: print(f"fewer than {n} are {a}"); bad = 1
sys.exit(bad)
PY
for d in prove prove/limits prove/calls prove/calls/alone prove/calls/odd prove/helped; do
  scripts/node.sh node harness/prove.mjs harness/$d "$at/$(basename $d)/answers.json"
done
