# Guide

How to prove things about your own contracts. [`Examples/Bank.lean`](../Examples/Bank.lean) is the best place to see it done. The program
`clarity`, which answers questions about a project without Lean, is in the [second part](#install).

## Set up

[Install Lean](https://lean-lang.org/install/), copy this repository's `lean-toolchain` next to your contracts, and add a
`lakefile.toml`:

```toml
name = "my-proofs"
defaultTargets = ["Proofs"]
# Stop a proof that runs away with a message, soon after it passes 6 GB of memory: in `lake build`, and in the editor.
moreLeanArgs = ["-M6000"]
moreGlobalServerArgs = ["-M6000"]

[[require]]
name = "lean-clarity"
git = "https://github.com/jakob-btc/lean-clarity"
rev = "v0.6.0" # a fixed version, since an update can break proofs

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

Avoid `set_option maxHeartbeats 0`. It turns off Lean's own limit on long proofs, and at the memory limit Lean can then crash without
naming the line.

The number after `version` in `clarity_contract` is the Clarity version that the contract was deployed with, from 1 to 7.

**From 0.5 to 0.6:** the chain that `Reached` and `ReachedStx` describe now also has contracts that are deployed later, so an induction on
one of them has a new case, `deploy`. `clar_run` now stops with a message at a value whose type isn't known.
`clar_keep` warns where the model can't follow a function, and `check_axioms` refuses what isn't a theorem.
`Stuck` and `Answer` have a new case, `noAnswer`.

**From 0.2 to 0.3:** the model now checks declared types wherever the VM does, so some proofs need changes. A call whose arguments don't have
the declared types aborts, and so does storing such a value. Use `world.Typed s` for what storage holds, instead of your own definition.
`FnDef` has a new field `types`, and `Decls.params` is gone.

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
| Get a run going again that stops at an operation | Say what type the value there has, for instance with `h : s.var contract "name" = some (.uint n)`, and use `clar_run [h]`. Without that, every operation would be possible |
| Use a function's proved specification instead of running it | `clar_stop "contract.fn"`, then `Out.Sat.use` |
| Show what a function can't change | `callN_changesOnly (by decide +kernel) ..`, in [`Clarity/Effects.lean`](../Clarity/Effects.lean). On a chain with other contracts that aren't known, `callN_changesOnly_append`. For a function that calls one of these, say a token that its caller names, `contractCall_changesHere`. [More below](#functions-that-call-contracts-nobody-knows) |
| Extend a fact about some functions to all that call them | `callN_staysWithin (by decide +kernel)`, also in [`Clarity/Effects.lean`](../Clarity/Effects.lean) |
| Show who a function works for | `contractCall_only (by decide +kernel)`, in [`Clarity/Guards.lean`](../Clarity/Guards.lean). [More below](#show-who-a-function-works-for) |
| Say that a token is a correct standard token (SIP-010), and use that | `Sip010` and `Sip010.transferred`, in [`Clarity/Token.lean`](../Clarity/Token.lean). [More below](#use-a-standard-token) |
| Use what holds for every contract, or prove such a fact | `Balanced`, `callN_keeps`, in [`Clarity/Invariant.lean`](../Clarity/Invariant.lean) |
| Reason about the sum of a map's entries | `SumIs`, or `SumAtMost` for a bound, in [`Clarity/Total.lean`](../Clarity/Total.lean). [More below](#say-what-a-map-adds-up-to) |
| Bound what an `as-contract?` block can take from its contract, whatever it calls | `asContract_caps`, in [`Clarity/Allowances.lean`](../Clarity/Allowances.lean) |
| Fail the build on a gap in a proof | `check_axioms theorem`, or `lake build --wfail` for all of them |
| Find out why a goal turned into `False` | `set_option trace.clarity.stuck true` |

## Three ways to prove something

**Run the function.** This is about the bank example's `deposit`, for any amount and any caller. It moves the caller's coins and
records them, or returns an error and changes nothing. `Sat` also allows a run that aborts, which the VM undoes. `clar_run` leaves one goal for each way the call can end:

```lean
theorem deposit (d : Nat) (ctx : Ctx) (s : State) (h : world.Typed s) (a : Nat) :
    (callN world (d + 5) true ctx bank "deposit" [.uint a] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ Booked s ctx.sender ctx.sender bank a (owed s ctx.sender + a) (total s + a) s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  …
  clar_run [h1, h2]
  …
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

## Say what a map adds up to

Clarity can't go through a map, so a contract keeps a total beside it. `SumIs f n` says that the amounts `f key` add up to exactly `n`. The bank
example states it for its users, as a part of being solvent:

```lean
structure Solvent (s : State) : Prop where
  sum : SumIs (owed s) (total s)
  …
```

`SumIs.set` carries this through a write to one entry, `SumIs.one` and `SumIs.two` bound the amounts of one user and of two, and `SumIs.zero` starts it for an
empty map. Use `SumAtMost` if the total may be more.

For a function that reads one entry, two commands do this for you:

```lean
clarity_sum Owed := world "SP….bank" "get-balance"
clarity_formula Covered := world "SP….bank" "invariant-covered" with "SP….bank" "sum-of-get-balance" Owed
```

`Owed s` is then the sum of what `get-balance` returns over all users, and `Owed.adds` proves it. In the property, `sum-of-get-balance` returns
that sum. `Owed.finite s` says that the map has finitely many entries. It does on any chain, but a proof needs to know it, so make it a part of your
invariant. The simp set `clar_state` knows what a write does to both. See [`Clarity/Sums.lean`](../Clarity/Sums.lean).

## Show who a function works for

`onlyFor` checks the source for a comparison of the caller with an owner. This is all it takes for a setting that only the owner can
change, in [`Examples/Owned.lean`](../Examples/Owned.lean):

```lean
contractCall_only (who := .caller) (keys := [.var owned "owner"]) (by decide +kernel) run
```

It says that if the call `run` succeeded, `contract-caller` was the address in the variable `owner`. `who := .sender` is for `tx-sender`,
and `who := .either` for a function that checks one or the other. With several keys, one of them let the address through:

| Key | Lets through |
| --- | --- |
| `.var c "owner"` | the address in a variable |
| `.field c "config" "owner"` | the address in a field of a variable |
| `.listed c "admins"` | those in a list that a variable holds |
| `.entry c "admins"` | those with an entry in a map. The entry may still say `false` |
| `.flag c "admins"` | those whose entry in a map is `true`, checked with `default-to false` or `(is-eq … (some true))` |
| `.entryField c "admins" "active"` | those whose entry in a map has `true` in that field, read with `default-to`, `unwrap!` or `unwrap-panic` |
| `.on c "open"` | everyone, while that variable is `true` |
| `.address addr!"SP….dao"` | a fixed address. For `(define-constant OWNER tx-sender)`, it is the one that deployed the contract |

The check follows the address through `let`, arguments, private functions and calls to other contracts. It understands `asserts!`,
`try!`, `unwrap!`, `if`, `and` and `or`. `clarity check` finds the keys for you, except `.on`.

With several keys, one of them is enough. If a function asks for two things, such as an entry and a switch, prove one theorem for each.

Nothing that isn't known runs before the check, so the same holds next to any other contracts `o`. `contractCall_only_append` says so, for a call in
`world ++ o`.

If the rule is more than that, and a function checks it and returns an error, prove once which addresses that function refuses
(`Refuses`). Then use `callN_guarded` if it is given `contract-caller`, or `callN_onlyFor` with `checks` for `tx-sender`. The
[hBTC project](../hbtc/README.md) checks an access table of 130 functions this way in a few seconds.

## Functions that call contracts nobody knows

A shop that takes any token calls a contract that its buyer names. That contract may do anything, also call the shop back. So what the shop's function
changes depends on an assumption, and `contractCall_changesHere` makes you write it down. This is from
[`Examples/Shop.lean`](../Examples/Shop.lean):

```lean
theorem buy_changes (calm : LeavesAlone world o ["transfer"]) :
    (contractCall (world ++ o) d sender caller shop "buy" args s).Leaves (SameHere world [.map shop "sales"] s) :=
  contractCall_changesHere (by decide +kernel) calm ..
```

- `LeavesAlone world o ["transfer"]` is the assumption: when a contract of `world` calls `transfer` of another contract, the variables, maps and tokens
  of `world` are the same afterwards. It is about every contract in `o`, in any state. If a single one calls back and changes something, the
  assumption is false, and the theorem says nothing, not even about a sale that is paid with another token.
- The list has to name every function that can be called outside `world`. If one is missing, the check fails.
- `SameHere` is about the contracts of `world`. It says nothing about STX or the storage of others. If your function moves STX itself, the
  check still asks for `.stx` in the list.
- If you have the source of every contract in `o`, prove the assumption with `LeavesAlone.of (by decide +kernel)`. The result is then about a
  chain with only these. A call to another contract has no answer in the model, and the theorem says nothing about it.

If a function calls such a contract before it checks who calls, `onlyFor` can't tell. `contractCall_fails_past` leaves out the steps before the check,
if they change nothing that it reads and can't end the call with a success. Then only the check has to be run, as in `refund_only` in the same file.

## Show what always holds

`Reached world o s` says that the chain can get to state `s`, from the deployment of `world` on, with any calls by anyone and any other
contracts `o`. `Reached.always` proves a property of all these states from one function at a time. The files that
`clarity prove --proof` writes use it.

For a property that depends on what STX your contracts hold, use `ReachedStx.always`. Others can only add to that, since STX leaves an
account only when it is `tx-sender`. [`Examples/Vault.lean`](../Examples/Vault.lean) shows in about 60 lines that a vault always holds
its recorded total. **It assumes that these contracts don't stack their STX**, as locked STX can't be spent. Check that for your own.

`Reached` and `ReachedStx` also cover other contracts that are deployed later, and whatever their top-level code calls.

### Contracts that join others already on the chain

`Reached` starts with nothing stored for any contract of `world`. If you deploy a contract for a token that people already hold, use `Joins`
and `After`. [`Examples/NewBank.lean`](../Examples/NewBank.lean) shows it for the bank and its coin:

```lean
theorem always_covered {o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) {s t u : State} (start : Joins world new o s t)
    (h : After [] world o t u) : Covered u
```

`Joins world new o s t` says that deploying the contracts `new` of `world` in state `s` leads to `t`. `After held world o t u` says that the
chain can get from `t` to `u`, where `held` are the contracts that don't stack their STX. `Joins.always` proves a property of all these states
`u` as `ReachedStx.always` does, but you only show that it holds after the deployment of `new`.

Of the contracts that were there before, this assumes only what the VM ensures: their storage has the declared types, and balances add up to
at most the supply. So take care of three things:

- **A new contract may already have tokens and STX.** Anyone can send some to its address before it is deployed, so a proof can't assume that its
  balance starts at 0.
- **`Typed` says nothing of constants that depend on the state.** If your property needs one of an old contract, such as `START#`, the
  property has to say what it is, and you have to assume that of `s`.
- **All of `new` is deployed with nothing in between.** If there were calls or blocks in between, use `Joins` once for each contract. The first one's
  `Joins.always` gives what the next one assumes of it.

### Rules about change over time

A rule compares a state `s` with any later one `t`: once frozen, always frozen, or a count that never goes down. Write it as `R s t`, and
`After.rule` proves it from three things: it holds if nothing has happened, every public function keeps it, and so does time passing.
[`Examples/Settings.lean`](../Examples/Settings.lean) shows three:

```lean
/-- Once frozen, it stays so, and the fee stays the same. -/
def Frozen (s t : State) : Prop := frozen s = true → frozen t = true ∧ fee t = fee s

theorem once_frozen (typed : world.Typed s) (balanced : Balanced s) (h : After [] world o s t) : Frozen s t
```

`clar_about`, `clar_leaves` and `clar_later` take the rule, and in brackets the other definitions that it uses.

- **"Not without notice" also has to say what is waiting.** That the fee is the same isn't enough to go on from one call to the next: the rule
  also says that whatever was asked for meanwhile comes after the notice. See `Notice` in the example.
- **If a rule needs something to be true at the start, make it a condition on `s`**, and show in the rule that it stays so. The
  [hBTC project](../hbtc/Hermetica/Notice.lean) does this for a waiting time of at least a day.
- **A notice that something changes isn't a notice of what it becomes.** The example's rule says that a fee can only change 144 blocks after some
  request. That it is the fee that was asked for holds there because each request starts the wait again. If a waiting request could be
  changed, the same rule would still hold, so add to it that what is waiting stays the same.
- **It says what can't happen**, not what can: "the owner can always unfreeze it" isn't such a rule.

### What only some accounts can do

"Nobody but a listed minter can create coins" isn't true of a chain with any other contracts: a listed one may let everyone in. What a check of
`contract-caller` or `tx-sender` does give is a rule about the transactions in which none of the listed ones takes part. `transact_without` proves it, for a list
`out` of accounts and contracts. [`Examples/Mint.lean`](../Examples/Mint.lean) shows it:

```lean
theorem only_listed {known : List Principal} {o : World} {s : State} (typed : world.Typed s) (boss : owner s ∈ known) (listed : ∀ p, Listed s p → p ∈ known)
    (apart : ∀ c ∈ world ++ o, c.id ∉ known) {sender : Principal} (other : sender ∉ known) (d : Nat) (p : Principal) (f : String) (args : List Value) :
    ((transact (world ++ o) d sender p f args s).result s).2.supply gold "gold" ≤ s.supply gold "gold"
```

- **Each step may assume that neither its caller nor `tx-sender` is in `out`.** `StepsWithout.of` gives you that for every function that you run, and `clar_keep` does the rest.
- **`apart` leaves the contracts in `out` out of this transaction**: any call to one of them fails, as if it weren't deployed. So the rule says
  nothing about a transaction that calls one, even if that call changes nothing. The same goes for a contract of your own that is on the list.
- **The property has to say that `out` stays complete.** Here it also says that the owner and everyone on the list are in `known`.

This is about calls. `deploy_without` says the same of deploying another contract, which can call yours: see `only_listed_deploy`.

## Use a standard token

`Sip010 world token depth` says that a token's `transfer` moves exactly the given amount or changes nothing, that its balance and supply
are what they should be, and that its other read-only functions return values of the right types.
[`Examples/Coin.lean`](../Examples/Coin.lean) proves it for a small token in a few lines, and the
[hBTC project](../hbtc/Hermetica/Tokens.lean) for sBTC and hBTC.

A contract that uses the token then needs only that, and not the token's code. After `clar_stop "coin.transfer"` the run stops at each
transfer, and `transferred` gives the ways it can have ended:

```lean
generalize hx : callN world _ _ _ _ "transfer" _ _ = x
rcases token_correct.transferred (memo := none) trivial hx with ⟨t, rfl, -, m⟩ | ⟨n, rfl⟩ | ⟨e, rfl⟩
```

Here `m : TokenMoved …` says what moved, and `m.var` and `m.map` that storage is as before. `Sip010` allows a token that refuses every
transfer. If you need one to succeed, prove `Token.Delivers` too. Read the `Token` that a theorem is about: its field `may` says whose
coins a call may send, and `needs` what storage has to hold.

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

If you don't need names of your own for the values, `clar_run_typed` does all of this: with `h : world.Typed s` among the assumptions, it gives
each variable and entry its declared type. The total is then `(s.varOf bank "total").nat`.

The fields of a tuple are in alphabetical order.

## What a statement leaves open

- **`Sat` doesn't say that a call succeeds.** It allows an abort. State the result, as `can_withdraw` does, if you need one.
- **Rules about a whole chain say nothing about a call that the model can't follow.** `Reached`, `Joins`, `After` and `transact_without` take a
  run that gets `stuck` as one that changes nothing, although the VM may go on. That takes one of the few things for which [the model has no
  answer](model.md#known-differences-from-the-vm), such as some uses of `replace-at?`. `clar_keep` warns if it meets one in your contracts, and
  `lake build --wfail` then fails. To be sure of a function, prove a theorem with `Sat` about it, which can't hold if a run gets `stuck`. For
  that, all contracts that it calls have to be known.
- **`Keeps`, `Leaves` and `Fails` say nothing about a run that gets `stuck`,** either. The source checks (`changesOnly`, `staysWithin`,
  `onlyFor`) therefore refuse a function that can call a contract outside the world, directly or through a trait. For a trait you
  can pass `closedWorld := true`; the result is then only about callees in the world. `changesHere` accepts such a call, under
  [an assumption](#functions-that-call-contracts-nobody-knows).
- **`onlyFor` can miss a check.** It doesn't follow one inside `not` or `match`, one that reads the field of an entry through a name from `let`, one that compares a field or a switch with `true`, or one more
  than five calls deep. Run such a function instead.
- **The source checks take time that grows with nested calls**, and give up 30 calls deep. A chain of 16 functions that each call
  the next one twice took 3 seconds, and 22 took 38.

## Checking the model against your contracts

A proof is only as good as the model, so replay your own contracts too. This runs from a clone of this repository, with your
project in a folder of it, as [`hbtc/`](../hbtc/README.md) is:

1. Write a recording script like [`harness/examples.mjs`](../harness/examples.mjs): deploy your contracts, name the functions
   whose every branch should be reached, and make calls.
2. Record and replay it as [`hbtc/scripts/compare.sh`](../hbtc/scripts/compare.sh) does.

## Install

From here on, this guide is about the program `clarity`. For Mac and Linux, this puts it into the current folder. It needs nothing else, not even Lean:

```bash
curl -fsSL "https://github.com/jakob-btc/lean-clarity/releases/latest/download/clarity-$(uname -s)-$(uname -m).tar.gz" | tar xz clarity
```

Move it to a folder on your `PATH`, or run it as `./clarity`. You need Lean only to [write proofs](#set-up) and to [have Lean check an
answer](#have-lean-check-the-answer).

On GitHub, a workflow can run it on every change. The step fails if a property is broken or a contract can't be used, but not if the answer is
"don't know":

```yaml
steps:
  - uses: actions/checkout@v7
  - uses: jakob-btc/lean-clarity@v0.6.0
    with: { run: prove Clarinet.toml }
```

## Look at your contracts first

This needs no proofs. It says which contracts of a Clarinet project the model can run, and answers these questions about each public
function:

```bash
clarity check Clarinet.toml
```

```text
✓ owned (Clarity 4)
  set-fee
    who      only if contract-caller is variable owner
    chooses  variable fee
    changes  variable fee

✓ bank (Clarity 4)
  withdraw
    who      anyone, as far as this can tell. It checks the caller against map balances
    moves    coin.coin of the contract
    changes  balances of coin.coin, map balances, variable total
```

| Line | Says | How sure |
| --- | --- | --- |
| `who` | who can call it with success | A limit that it names, or "nobody", has a proof, `callN_onlyFor`. That "anyone" can call isn't proven |
| `changes` | everything it could change, for any caller and arguments | Proven by `callN_changesOnly`, unless there is a line `unsure` |
| `moves`, `mints` | whose tokens and STX it could move, other than the caller's own, and which tokens it could create | Read from the source and tested, not proven |
| `acts` | where it calls a contract that isn't here as itself, without letting it move funds. That contract can still do what others allow this one to do. It is a place to look if the caller names it | Read from the source, not proven |
| `chooses` | variables and maps that it could set to a value that the caller or the source decides, such as a fee or an owner | Read from the source, not proven |
| `shifts` | variables that it could change by an amount that the caller decides, as in `(+ (var-get fee) by)` | Read from the source, not proven |

At the end it lists the places to look first: functions that move money, mint, choose a setting or act for the caller's contract, and for
which it found no limit on who can call them. A function that shifts a variable is listed if it moves no tokens or STX. If it does, the
variable is a total, as a rule. An entry in a map is no limit if anyone can get one. **These aren't bugs.** Anyone may withdraw their own
money. The list says where a missing check would hurt.

It can also miss a place:

- A map entry that the caller can shift by some amount isn't listed. Many functions do that, such as votes.
- A line such as `only if check-is-owner accepts tx-sender` says nothing until you have read that check. These checks are listed at the end.
- If a function compares the caller with the address that pays, as the standard `transfer` does, it isn't listed. Whether the comparison
  is enforced isn't checked.
- If a function that adds admins compares its caller with something, but doesn't enforce it, that function is listed. The functions that only
  admins can call aren't.
- A token that the caller names can be a hostile contract. Called with `as-contract`, it can take anything that the contract has.

The command uses the contracts that `clarinet` has downloaded for the project, in `.cache/requirements`. `--json` prints the answers for
other tools, and `--lean` prints the start of a proof file. From a clone of this repository, `scripts/lean.sh lake exe clarity check …`
runs it in Docker, for files inside the clone.

## See every way a function can end

**Experimental.** This also needs no proofs. It runs a function on unknown inputs and lists its results:

```bash
clarity explore --function bank.withdraw Clarinet.toml
```

```text
bank
  (withdraw amount)
    (err u200)
      when   (> amount balance)
    (err u3)
      when   (is-eq amount u0)
    (err u1)
      when   (< (ft-get-balance coin.coin current-contract) amount)
    (ok true)
      otherwise
      writes (map-set balances {owner: tx-sender} {amount: (- balance amount)})
             (var-set total (- (var-get total) amount))
      moves  amount coin.coin from current-contract to tx-sender
    aborts
      underflow when (< (var-get total) amount)
    where
      balance = (default-to u0 (get amount (map-get? balances {owner: tx-sender})))
```

- **Read the results from the top.** The first one whose conditions hold is the one that happens, unless the function aborts.
- **Storage and balances are those before the call.** `writes` lists only what no later step may have changed again.
- **`see also`** names functions that run as one step and are listed on their own below: one that a loop runs for every item, when the list
  is unknown or has more than 20 items, and a long function that this one calls. `result#1` is what a step gives, and `(after#1 …)` is storage
  after it. The numbers say nothing about the order. A step can abort for the reasons in its own list.
- **`aborts`** says what sets each abort off, if the function gets that far. If nothing does at that point, it says which condition led there. `--json` has all the conditions.
- **`not followed`** names what it left out or had to guess. If neither a function nor what it refers to has this line, the list is complete,
  apart from what is below. It doesn't follow calls to contracts that aren't there or that the caller names. These can also abort, and can
  change storage, even that of the contract that makes the call: the VM lets another contract call back into it.

It doesn't list aborts for cost, for a value of the wrong type, or because one owner moves more of a token in a transaction than the VM can
add up. It takes for granted that balances add up to no more than the supply, and that a public function is called by someone else than
its own contract, for someone else; the lists of functions under `see also` hold for any caller. Nothing here is proven, but it is [compared with the VM](model.md#real-contracts).

Without `--function` it lists every public function. The option can be repeated, and then also takes read-only and private functions.

## Suggest post-conditions

**Experimental.** [Post-conditions](https://docs.stacks.co/post-conditions/overview) are the limits that a wallet shows before you sign: who may send how much. If a call goes beyond
them, the chain undoes it. This works out what a function sends whenever it succeeds:

```bash
clarity post-conditions --function market.buy Clarinet.toml
```

```text
market
  (buy id)
    tx-sender         sends exactly  (get price (unwrap-panic (map-get? listings id))) STX  (read before signing)
    current-contract  sends          id item
```

- **List all of them, and deny everything else.** Burned tokens count as sent. `current-contract` is the contract itself.
- **`exactly`** means the same amount in every call that succeeds. Otherwise it says `at most`. An item that only leaves in some cases `may` be sent.
- **`the largest of`** lists the amounts of different ways to succeed. Leave out one that can't be worked out, such as a quotient by zero or what
  is in an entry that isn't there: it belongs to another way. If that leaves none, leave out the whole line.
- **`read before signing`** marks amounts that depend on storage or balances. Read them for the block you sign at. Someone else's call may
  come first and change them, so your app has to choose a margin, and for what a pool sends you, the least that you accept.
- **`add up`** names two payers that can be the same address. The chain then counts what they send together.
- **`no suggestion`** comes with the reason. Most often the function calls a contract that the caller names, or pays in a loop.

It says what the contract does, not whether that is fair: a contract that takes everything gets a suggestion that allows it. It doesn't cover
STX that are locked for stacking, which have conditions of their own. Nothing here is proven, but it is [compared with the VM](model.md#real-contracts).

## Try to prove a property without Lean

**Experimental.** Write a property as a read-only function whose name starts with `invariant-`, as for the fuzzer Rendezvous. It must
always return `true`, whatever its arguments. Put it in the contract, or beside `bank.clar` in `bank.tests.clar`:

```clarity
(define-read-only (invariant-covered)
  (<= (var-get total) (unwrap-panic (contract-call? .coin get-balance current-contract))))

(define-read-only (invariant-exact)
  (is-eq (var-get total) (unwrap-panic (contract-call? .coin get-balance current-contract))))
```

```bash
clarity prove Clarinet.toml
```

```text
✓ invariant-covered is proved
✗ invariant-exact is broken, after
    (mint u1000000000000 .bank) of coin, sent by ST2CY5V39NHDPWSXMW9QDT3HC3GD6Q6XX4CFRK9AG
Proved by a program that isn't itself proven, for what docs/model.md takes for granted.
```

There are three answers:

- **Proved:** it holds after deployment, and every public function of the project keeps it, whoever calls it and with any arguments. So
  do the passing of time and the deployment of the project's other contracts. This also covers contracts that are given as a trait, and
  those outside the project that are called on the way and call back.
- **Broken:** in the model, these calls lead to a state in which it isn't true. They come from a search that prefers the functions
  that change what the property looks at, and what those need first. It also lets time pass. For a contract that users bring, such as a token,
  it may use a simple one of its own, called `stand-in-…`. With `--json`, `standIns` has its source. The VM can still differ, mostly for
  calls that come back to a function that is still running, which it refuses. The answer then says so.
- **Don't know:** neither worked. It names the function for which the proof failed, and the case. It also lists the contracts that the project
  lacks. Adding them can help.

A property may be true and still not follow from itself: that a fee stays below its limit also needs that nobody can ask for a higher one.
`clarity prove` then looks for such helper properties by itself, and shows those that it needed. They are proved as well:

```text
✓ invariant-fee-limited is proved, with the help of
    (match (map-get? requests "fee") value-1 (match (get value value-1) value-2 (<= value-2 u100) true) true)
```

Names that start with `any-` stand for any value. The search ends after two minutes. If it finds nothing, you can write a
helper yourself, as another `invariant-`.

"Proved" is weaker here than for a Lean theorem: the program that finds the proof isn't itself proven, and it
[takes some things for granted](model.md#what-clarity-prove-takes-for-granted). You can [have Lean check it](#have-lean-check-the-answer). With several properties, each may rely on the others that are proved.

### Sums over a map

"The vault can pay everyone" is about the sum of all claims, but Clarity can't go through a map. So write a function for one entry, and one
named `sum-of-` and its name, exactly as here:

```clarity
(define-read-only (claim-of (id uint)) (default-to u0 (get amount (map-get? claims id))))
(define-private (sum-of-claim-of) u0)

(define-read-only (invariant-pays-everyone)
  (<= (sum-of-claim-of) (unwrap-panic (contract-call? .coin get-balance current-contract))))
```

For `clarity prove`, `(sum-of-claim-of)` is then the sum of `claim-of` over all ids. To count entries, return `u1` for each that is there. The function
for one entry

- returns an unsigned number, never aborts, and is `u0` where there is no entry;
- reads only maps of its own contract, and depends on nothing else but its arguments;
- uses all its arguments in the key of each map that it reads, as they are and with the types that the key has;
- doesn't write, or use another sum.

Otherwise the answer is "don't know", and says why. If a sum is larger than any number in Clarity, asking for it aborts, so the property is broken.
Only `invariant-` properties can use sums. Everywhere else, such as in Rendezvous, `sum-of-claim-of` is just `u0`.

### Have Lean check the answer

With `--proof` and a folder, `clarity prove` writes a Lean proof for the properties that it proved, and Lean checks it. This runs in a [project with Lean](#set-up):

```bash
lake exe clarity prove --proof proofs Clarinet.toml
```

```text
✓ invariant-covered is proved, and Lean confirms it
```

Then you no longer have to trust `clarity prove`, only Lean, [the model](model.md) and what the theorem says. `proofs/Proof.lean` ends with one
theorem for each property: in every state that the chain can get to from the deployment on, whatever other contracts there are, a call of
the property returns `true`. Here, the contracts are deployed one after the other, in the order of the list `world`, with nothing in between.
So it doesn't cover a token that was in use before your contract was deployed. For that, there is only what `clarity prove` says, or a proof with
[`Joins`](#contracts-that-join-others-already-on-the-chain).
If a property uses a [sum](#sums-over-a-map), its theorem says that there is a number `n` which is exactly that sum, that `n` fits into a Clarity
number, and that the property returns `true` if `(sum-of-claim-of)` returns `n`.
Next to the proof are the contracts that it is about, together with their properties. The folder must be a new one, or one from an earlier run,
whose files are replaced.

A property without "Lean confirms it" is proved as before, but Lean couldn't follow. That happens with very large functions, with STX balances, and
where it matters what has changed in the middle of a call to another contract. One function that Lean can't follow can cost all properties their
confirmation, and so can one that takes more than 6 GB of memory. If [the model has no answer](model.md#known-differences-from-the-vm) for some
way through a function, Lean confirms none. A [sum](#sums-over-a-map) is only confirmed if its function looks at one entry of one map, and if the sum
always fits into a Clarity number.

For a [property about calls](#properties-about-calls), the theorem says that the test passes in each of these states: it returns no error, and its
own code doesn't abort, for all arguments, whoever runs it from outside the project. If it uses `any-call`, that is so for any one call of the
project's contracts in its place, by whoever runs the test.
[`Clarity/Test.lean`](../Clarity/Test.lean) defines what running a test means.

With `--json`, each proved property has `"lean": true` if Lean confirmed it, and `false` if not, or if you didn't ask.

### In CI

`clarity prove` exits with 0 if nothing is broken, also when it doesn't know. It exits with 1 if a property is broken, a contract can't be
used or can never be deployed, or `--proof` ends with "Lean confirms none of them", and with 2 if there is nothing to ask or an option is wrong. Functions
that look like properties and aren't, such as a public `test-` function, are named and not looked at.

Most projects take less than half a minute, some a few. After ten, it stops. For a large project, `--function` picks single properties. It
leaves out the others that they may rely on, so name those, too.

### Properties about calls

What a call does, or who can do something, takes a private function whose name starts with `test-`, again as for Rendezvous. It returns
`(ok true)` if all is well, `(ok false)` if the case doesn't count, and an error if the property is broken:

```clarity
(define-private (test-withdraw-pays-out (amount uint))
  (let ((before (get-balance tx-sender)))
    (asserts! (is-ok (withdraw amount)) (ok false))
    (ok (asserts! (is-eq (get-balance tx-sender) (- before amount)) (err u1)))))

(define-private (any-call) true)

(define-private (test-only-owner-withdraws (who principal))
  (let ((before (get-balance who)))
    (any-call)
    (ok (asserts! (or (>= (get-balance who) before) (is-eq tx-sender who)) (err u1)))))
```

`any-call` stands for a call of any public function of the project, with any arguments, by whoever runs the test. Define it exactly as
above and use it once, in the test itself, not inside `as-contract` or `restrict-assets?`. Rendezvous has nothing like it, and would only
see that nothing happens.

- **Proved:** no one can make the test fail, whatever its arguments, from any state that the proved `invariant-` properties allow. If "don't
  know" names a state that can't come about, write an `invariant-` that says so.
- An abort in a public function that the test calls ends the test, and is no failure: the VM undoes that call. An abort in the test's own code
  is one. If it can only come from a number that is too large, the answer names it: "proved, unless a number in the test is too large". With `--json`
  that is `proved-unless`. To rule such numbers out, return `(ok false)` for them.
- **So a test can't show that a call succeeds.** `(ok (asserts! (is-ok (withdraw)) (err u1)))` is also proved if `withdraw` always aborts, and a test
  that always returns `(ok false)` is proved, too. Use a Lean theorem for that, as `can_withdraw` in [`Examples/Bank.lean`](../Examples/Bank.lean).
- **`any-call` is one call, not a transaction.** Another contract can call yours several times in one transaction, so "at most 5 per call" isn't "at
  most 5 per transaction".
- **Put a test beside the contract whose functions it calls.** In a `contract-call?`, `contract-caller` is the contract with the test, not whoever
  runs it. So a test elsewhere that `set-fee` always fails says nothing about users who call `set-fee` themselves.
- A test with a loop in its own code can't be proved.
- To break a test, `clarity prove` only tries the functions of its own contract as `any-call`, and only accounts run it.
