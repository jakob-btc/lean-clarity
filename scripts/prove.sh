#!/usr/bin/env bash
# Checks `clarity prove` on properties whose answers are known: one named invariant-true-… or test-true-… must not be called broken,
# and one named invariant-false-… or test-false-… must not be called proved. One named test-unless-… is proved unless a number is too large. What it calls broken must be so on the VM. Lean must confirm most of what is proved, and refuse a proof once its contract is changed.
set -euo pipefail
cd "$(dirname "$0")/.."
at=harness/out/prove-traps
rm -rf "$at"; mkdir -p "$at"
# first as it is used, then with nothing left out of the proof and more runs to contradict it
scripts/lean.sh bash -c 'lake build --quiet clarity || exit 1; at=$1
  clarity() { lake env .lake/build/bin/clarity prove --json "$@"; [ $? -le 1 ]; }
  jobs=()
  for d in prove prove/limits prove/calls prove/calls/alone prove/calls/odd prove/calls/large prove/calls/deep prove/helped prove/sums prove/holes prove/holes/lacking prove/holes/early prove/holes/gate prove/holes/back; do
    out=$at/$(basename $d); mkdir -p $out
    # the invariant of `alone` costs Lean two minutes, for nothing
    proof=(--proof $out/lean); [ $d != prove/calls/alone ] || proof+=(--function test-true-key-from-holder --function test-true-hand-nothing --function test-true-quotient)
    clarity "${proof[@]}" harness/$d/Clarinet.toml > $out/answers.json & jobs+=($!)
    clarity --runs 5000 harness/$d/Clarinet.toml > $out/all.json & jobs+=($!)
  done
  for j in "${jobs[@]}"; do wait $j || exit 1; done
  cd $at/helped/lean; fees=$(ls *.fees.clar); cp $fees $fees.kept
  sed -i "s/(<= value u100)/(<= value u101)/" $fees; ! cmp -s $fees $fees.kept || exit 1
  cd - > /dev/null; if lake env lean $at/helped/lean/Proof.lean > $at/helped/changed.txt; then echo "Lean confirms a proof whose contract was changed"; exit 1; fi
  grep -q "not shown" $at/helped/changed.txt || exit 1
  # as text, for a contract of Clarity 2 whose tests have a public function that would break the property, with a helper about the block height
  lake env .lake/build/bin/clarity prove --proof $at/old --function invariant-true-started harness/prove/old/Clarinet.toml > $at/old.txt || true
  grep -q "invariant-true-started is proved, and Lean confirms it, with the help of" $at/old.txt || { cat $at/old.txt; exit 1; }
  # what it says about a project that can never be deployed, and about what it leaves out
  for d in dead round; do
    code=0; lake env .lake/build/bin/clarity prove harness/prove/holes/$d/Clarinet.toml > $at/$d.txt 2>&1 || code=$?
    [ $code = 1 ] && grep -q "can never be deployed" $at/$d.txt && ! grep -q "✓" $at/$d.txt || { cat $at/$d.txt; exit 1; }
  done
  lake env .lake/build/bin/clarity prove harness/prove/old/Clarinet.toml 2>&1 | grep -q "^test-set of .* isn.t looked at" || exit 1
  if lake env .lake/build/bin/clarity prove --proof $at/typo --function invariant-tpyo harness/prove/old/Clarinet.toml > /dev/null 2>&1; then echo "a property that does not exist is fine"; exit 1; fi
  mkdir -p $at/mine; echo mine > $at/mine/a.clar
  if lake env .lake/build/bin/clarity prove --proof $at/mine harness/prove/old/Clarinet.toml 2> /dev/null > /dev/null; then echo "--proof writes into any folder"; exit 1; fi
  [ "$(ls $at/mine)" = a.clar ] || exit 1
  echo mine > $at/mine/Proof.lean; lake env .lake/build/bin/clarity prove --proof $at/mine harness/prove/old/Clarinet.toml > /dev/null 2>&1 || true
  [ "$(cat $at/mine/Proof.lean)" = mine ]' _ "$at"
python3 -I - "$at" <<'PY'
import json, sys
bad = 0
for name, least in (("answers", {"proved": 56, "broken": 82}), ("all", {})):
    answers = [a for d in ("prove", "limits", "calls", "alone", "odd", "large", "deep", "helped", "sums", "holes", "lacking", "early", "gate", "back") for a in json.load(open(f"{sys.argv[1]}/{d}/{name}.json"))]
    said = {a["contract"].split(".")[1] + "." + a["property"]: a["answer"] for a in answers}
    wrong = [p for p, a in said.items() if (a, p.split("-")[1]) in (("proved", "false"), ("broken", "true"), ("proved-unless", "false"), ("proved-unless", "unclear")) or (p.split("-")[1] == "unless" and a != "proved-unless")]
    if name == "answers":
        lean = [a for a in answers if a.get("lean")]
        print(f"Lean confirms {len(lean)} of {sum(a['answer'] == 'proved' for a in answers)}")
        if len(lean) < 42 or any(a["answer"] != "proved" or "-false-" in a["property"] for a in lean): print("  WRONG: too few, or one that isn't so"); bad = 1
    count = {a: sum(v == a for v in said.values()) for a in ("proved", "proved-unless", "broken", "unknown")}
    print(f"clarity prove: {len(said)} properties, {count['proved']} proved, {count['proved-unless']} unless a number is too large, {count['broken']} broken, {count['unknown']} unknown; {len(wrong)} wrong")
    for p in wrong: print(f"  WRONG {p}: {said[p]}")
    bad |= bool(wrong) or not said
    for a, n in least.items():
        if count[a] < n: print(f"fewer than {n} are {a}"); bad = 1
sys.exit(bad)
PY
for d in prove prove/limits prove/calls prove/calls/alone prove/calls/odd prove/calls/large prove/calls/deep prove/helped prove/sums prove/holes prove/holes/lacking prove/holes/early prove/holes/gate prove/holes/back; do
  scripts/node.sh node harness/prove.mjs harness/$d "$at/$(basename $d)/answers.json"
done
