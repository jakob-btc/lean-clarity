# Guide

How to prove things about your own contracts. [`Examples/Bank.lean`](../Examples/Bank.lean) is the best place to see it done.

## Look at your contracts first

This needs no proofs. It says which contracts of a Clarinet project the model can run, and what each public function could change,
whoever calls it and with any arguments:

```bash
lake exe clarity Clarinet.toml
```

```text
✓ bank (Clarity 4)
    deposit can change balances of coin.coin, map balances, variable total
    withdraw can change balances of coin.coin, map balances, variable total
```

`--json` prints the same for other tools, and `--lean` prints the start of a proof file. Contracts that aren't in the project have to be
given too, as files. From a clone of this repository, `scripts/lean.sh lake exe clarity …` runs it in Docker, for files inside the clone.

## Set up

[Install Lean](https://lean-lang.org/install/), copy this repository's `lean-toolchain` next to your contracts, and add a
`lakefile.toml`:

```toml
name = "my-proofs"
defaultTargets = ["Proofs"]

[[require]]
name = "lean-clarity"
git = "https://github.com/jakob-btc/lean-clarity"
rev = "v0.2.1" # a fixed version, since an update can break proofs

# Rebuild the proofs when a contract changes.
[[input_dir]]
name = "contracts"
path = "contracts"
text = true
filter.extension = ["clar"]

[[lean_lib]]
name = "Proofs"
needs = ["contracts"]
```

Write your proofs in `Proofs.lean`, starting with `import Clarity`, and run `lake build` in that folder; contract paths are
relative to it. Keep the contracts in the folder that `input_dir` names. Lake doesn't watch other files, so if one changed there, the
last build would still look good.

The number after `version` in `clarity_contract` is the Clarity version that the contract was deployed with, from 1 to 7.

## Reference

| To | Use |
| --- | --- |
| Load a contract | `clarity_contract Name from "file.clar" at "SP….name" version 4` |
| Say which contracts can call each other | `clarity_world w := [A, B]` |
| Call a function as a user / as anyone | `transact w depth user contract "fn" args state` / `callN w depth true ctx contract "fn" args state` |
| Say what storage holds | `world.Typed s`, `h.var`, `h.map` and `simp only [clar_typed]`, in [`Clarity/Typed.lean`](../Clarity/Typed.lean). [More below](#say-what-storage-holds) |
| State something for any arguments | `callN_takes`: a call whose arguments don't have the declared types aborts, so only the others matter. Inside a run, `clar_args h` does this |
| State that a call succeeds | Give arguments of the declared types, since it aborts otherwise. For a contract given as a trait, say which one it is: a call to it aborts if it doesn't fit |
| Use a constant that depends on the state, say `START` | Assume that it was set: `s.var contract "START#" = some v`. Deployment sets it. In a state without it, a function that uses it is stuck |
| State what a call does | `(callN …).Sat fun result state' => …`. An abort is allowed; running into something the model has no answer for is not |
| Turn that into "succeeded or changed nothing" | `Out.Sat.result` |
| Run the contract inside a proof | `clar_step` for one pass, `clar_run` to split on every open condition |
| Use a function's proved specification instead of running it | `clar_stop "contract.fn"`, then `Out.Sat.use` |
| Show what a function can't change | `callN_changesOnly (by decide +kernel)`, in [`Clarity/Effects.lean`](../Clarity/Effects.lean) |
| Extend a fact about some functions to all that call them | `callN_staysWithin (by decide +kernel)`, also in [`Clarity/Effects.lean`](../Clarity/Effects.lean) |
| Show who a function works for | `callN_guarded (by decide +kernel)`, in [`Clarity/Guards.lean`](../Clarity/Guards.lean) |
| Use what holds for every contract, or prove such a fact | `Balanced`, `callN_keeps`, in [`Clarity/Invariant.lean`](../Clarity/Invariant.lean) |
| Reason about the sum of a map's entries | `SumAtMost` in [`Clarity/Total.lean`](../Clarity/Total.lean) |
| Fail the build on a gap in a proof | `check_axioms theorem`, or `lake build --wfail` for all of them |
| Find out why a goal turned into `False` | `set_option trace.clarity.stuck true` |

## Three ways to prove something

**Run the function.** This is about the bank example's `transfer`, for any amount and any caller. It moves only the coins of the
account that signed the transaction (`tx-sender`), or returns an error and changes nothing. `Sat` also allows a run that aborts, which
the VM undoes. `clar_run` leaves one goal for each way the call can end:

```lean
theorem transfer (d : Nat) (ctx : Ctx) (s : State) (a : Nat) (src dst : Principal) :
    (callN world (d + 3) true ctx coin "transfer" [.uint a, .principal src, .principal dst] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ ctx.sender = src ∧ Moved s src dst a s' ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_run
  all_goals …
```

**Read what it can write.** `cellsWritten` lists everything a function could write, including through the contracts it
calls, and `callN_changesOnly` proves that it writes nothing else. One line shows that the bank touches only its own
records and the coins:

```lean
theorem bank_changes … : (callN world d true ctx bank f args s).Keeps
    [.var bank "total", .map bank "balances", .ft coin "coin"] s := …
```

**Extend one fact to every caller.** `staysWithin` combines both ways of proving. You prove one fact about the few functions that
matter, and the source check extends it to whatever calls them. In [`Examples/Split.lean`](../Examples/Split.lean) that fact is that `transfer` never lowers the bank's coins
unless the bank calls it. One more line shows the same for a contract that makes several transfers, without running it.

For permissions there is `guardedBy`: it checks that a function can't succeed for a caller that a check such as
`check-is-owner` refuses. [`Examples/Owned.lean`](../Examples/Owned.lean) is a small example. The [hBTC project](../hbtc/README.md)
checks an access table of 130 functions this way in a few seconds.

## Say what storage holds

A theorem about a function that reads a variable or a map has to say what is there. Without that, the run gets `stuck`, and the goal
turns into `False`. Assume `world.Typed s`: every variable is set, and everything stored has the type that its contract declares. That
isn't a restriction. The VM checks each value before it stores it, and so does the model, so the library proves for every contract that
it holds after deployment (`World.typed_deployed`) and that no call can change it (`World.Typed.call`).

`clar_typed` turns a declared type into the value's parts. This reads the bank's total, where `total s` is the number:

```lean
theorem read_total {s : State} (h : world.Typed s) : s.var bank "total" = some (.uint (total s)) := by
  obtain ⟨v, hv, ht⟩ := h.var bank "total" rfl
  simp only [clar_typed] at ht
  obtain ⟨n, rfl⟩ := ht
  simp [total, hv]
```

`h.map` does the same for a map. An entry can also be missing, so it gives two cases. Then pass those facts to the tactic:

```lean
  have h1 := read_total h
  have h2 := read_balance h ctx.sender
  simp only [clar_find, key] at h1 h2 ⊢
  rcases h2 with h2 | h2 <;> clar_run [h1, h2]
```

The fields of a tuple are in alphabetical order.

## What a statement leaves open

- **`Sat` doesn't say that a call succeeds.** It allows an abort. State the result, as `can_withdraw` does, if you need one.
- **`Keeps`, `Leaves` and `Fails` say nothing about a run that gets `stuck`.** The source checks (`changesOnly`, `staysWithin`,
  `guardedBy`) therefore refuse a function that can call a contract outside the world, directly or through a trait. For a trait you
  can pass `closedWorld := true`; the result is then only about callees in the world.
- **`guardedBy` is for checks of the immediate caller**, such as `(check-is-owner contract-caller)`. For a check of `tx-sender`,
  run the function.
- **The source checks take time that grows with nested calls**, and give up 30 calls deep. A chain of 16 functions that each call
  the next one twice took 3 seconds, and 22 took 38.

## Checking the model against your contracts

A proof is only as good as the model, so replay your own contracts too. This runs from a clone of this repository, with your
project in a folder of it, as [`hbtc/`](../hbtc/README.md) is:

1. Write a recording script like [`harness/examples.mjs`](../harness/examples.mjs): deploy your contracts, name the functions
   whose every branch should be reached, and make calls.
2. Record and replay it as [`hbtc/scripts/compare.sh`](../hbtc/scripts/compare.sh) does.
