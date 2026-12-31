# The model: coverage, trust and known differences

## What it supports

Every function and keyword of Clarity 1 to 7, as mainnet runs them now (epoch 4.1), except for the differences at the end of this
page. Where the model has no answer, the parser refuses the contract or the run stops with `stuck`, which no theorem in the `Sat` form
allows. So a gap can't make such a theorem true by accident. Theorems about a whole chain, such as `Reached.always`, do pass over such a run: see [what a
statement leaves open](guide.md#what-a-statement-leaves-open).

Load only contracts that the VM accepts, such as deployed ones. The loader isn't a type checker, and doesn't report most mistakes. It
does refuse contracts that would run differently here. Two cases can surprise, because the VM accepts them: tuples with different
fields that go into one list, variable or parameter, and `is-eq` on two traits (compare their `contract-of`). If a contract calls
through a trait from another contract, add that contract to the world too. The model compares the called function with the trait, as the
VM does, and aborts if its parameters or its result don't fit.

| | |
| --- | --- |
| **Numbers** | `uint` and `int`: arithmetic, comparison, bits, shifts, `sqrti`, `log2`, and conversions to and from text and buffers |
| **Sequences** | lists, buffers and strings; `map` over one or several, `fold` and `filter`, with your own functions or built-in ones; `append`, `concat`, `as-max-len?`, `element-at?`, `index-of?`, `slice?`, `replace-at?` |
| **Assets** | STX; fungible tokens, with or without a maximum supply; NFTs; `as-contract?` and `restrict-assets?` with their allowances |
| **Hashes** | `sha256`, `sha512`, `sha512/256`, `hash160`, `keccak256`, and `to-consensus-buff?` |
| **The rest** | optionals, responses and tuples; `try!`, `asserts!`, `unwrap!`, `match` and the other control flow; data variables and maps; `contract-call?`, also through traits; `print`; block time and heights; calls at the top level of a contract |
| **Signatures and Bitcoin** | `secp256k1-recover?`, `secp256k1-verify`, `secp256k1-decompress?`, `secp256r1-verify`, `ed25519-verify`, `verify-merkle-proof`, `get-bitcoin-tx-output?` |
| **Accounts and values** | `principal-of?`, `principal-construct?`, `principal-destruct?`, `stx-account`, `contract-hash?`, `to-ascii?`, `from-consensus-buff?` |
| **The chain** | block, tenure and Bitcoin block information, `stx-liquid-supply`, `tx-sponsor?` |
| **Older contracts** | `as-contract`, `block-height`, `element-at`, `index-of`, `get-block-info?` and the `(tuple …)` form; `at-block`, which the VM now always aborts |

What a contract asks about past blocks, contract hashes, stacked STX and the sponsor is part of the state (`State.chain`). A theorem
about every state holds whatever the chain answers.

A constant that depends on the state, such as `(define-constant START burn-block-height)`, is set at deployment. The state has it as a
data variable with `#` after its name (`START#`), which no source can name, so nothing else writes it.

As in the VM, a value that doesn't have its declared type can't be stored, or passed to a function: the run aborts. (Lists have one [exception](#known-differences-from-the-vm).) So from
deployment on, every variable, map and NFT holds what its contract declares. [`Clarity/Typed.lean`](../Clarity/Typed.lean) proves that
for all contracts.

Some facts hold for every contract, whatever its code: [`Clarity/Invariant.lean`](../Clarity/Invariant.lean) proves that no transaction
can make a token's balances add up to more than its supply. So a theorem may assume it (`Balanced`), and doesn't need to assume that a
transfer fits 128 bits. `callN_keeps` proves the same for any other property that the built-in functions keep.

A call runs with a limit on how deep further calls can nest, its depth. [`Clarity/Depth.lean`](../Clarity/Depth.lean) proves that the
limit decides only whether there is an answer: one found at some depth is the answer at every greater depth.

## What you have to trust

- **Lean's kernel** and its three standard axioms. `check_axioms` fails the build if a theorem uses anything else.
- **The model** in [`Clarity/Eval.lean`](../Clarity/Eval.lean). That it equals the VM is tested, not proved. Random calls are
  recorded on the official VM and replayed in Lean. The result, the kind of abort, print events, transfers and burns, data
  variables, STX, token balances and supplies (as the sum of balances) must match after every step, and so must the map entries
  and NFT owners that a recording script lists. The calls go to contracts written to reach every outcome of every built-in, and to
  contracts generated at random. They also go to [real contracts](#real-contracts).
- **The parser** in [`Clarity/Parse.lean`](../Clarity/Parse.lean). How it reads each contract is compared with the official
  parser's syntax tree. How that becomes the model's own language is tested only by the calls above.
- **Hashes and signatures** are computed as the VM does, and tested. Nothing is proved about how hard they are to forge: a theorem that
  needs that has to assume it.
- **Your statements.** A proof shows that a contract meets its statement, not that the statement is what you meant.

## Real contracts

`harness/corpus.json` lists 1,044 contracts from mainnet: some chosen at random, and what those use. The loader accepts 1,040 of them.

872 have functions that can be called. `scripts/corpus.sh` made 33,055 random calls to 761 of these, with everything they use deployed as
well. The model gave the VM's result, events, transfers, variables and balances each time. Two more runs with other calls had no
difference either. The other 111 were left out:

| Contracts | Why |
| --- | --- |
| 89 | They use a contract that isn't on the list |
| 6 | The loader refuses them, or something they use. [See below](#known-differences-from-the-vm) for what it doesn't support |
| 16 | Their deployment fails on the simulator |

About a third of the calls to public functions succeed. Most others end in an error of the contract's own, so this says less about code
that is hard to reach. Map entries and NFT owners are compared only through what functions return, and so are the balances of one token
(sBTC) for 27 contracts, where the simulator shows two contracts' tokens as one. Another 49 calls were left out: 42 use a stacking
contract that the network has retired, and 7 pass a contract the wrong number of arguments. The contracts run at testnet addresses, since
the simulator is a testnet, and the network's own contracts for names and stacking start with the variables that the simulator reports.

`clarity check` gives answers for 1,040 of the contracts, 6,767 public functions, in 20 seconds. What it says of whose money a function can move
isn't proven, so `scripts/corpus.sh` compares it with 7,883 successful calls. None contradicts it. In 120 cases a contract or someone else than
the signer paid, and the answer covered each of them. This doesn't test which settings a function chooses, or the list of places to look.

`clarity explore` lists the ways to end of each of those 6,767 functions. For 5,603 of them this list is complete, though a function that it refers
to may have a `not followed` line of its own. Another 615 only leave out what a contract that the caller names does.
`scripts/explore.sh` compares it with the calls above. For 33,045 of them exactly one listed outcome applies, and it has the result, the storage and,
where the list gives them all, the movements that the VM had. For this, the interpreter runs what the list shows as one step, such as a loop. In the
other 10, something that isn't known decides. None contradicts it.

`clarity post-conditions` was tried on the same 6,767 functions. 2,396 of them are seen to pay something, and it makes a suggestion for 1,331 of
these, 56%. For another 1,173 it isn't known whether they pay, mostly because they call a contract that the caller names or that isn't on the
list. In the calls above, 158 functions paid something, and 114 of them have a suggestion. `scripts/post-conditions.sh` checks the answers against the 6,898
successful calls that have one, even if it is that nothing moves: the chain would have refused none. Of the 1,317 amounts, 1,107 are exactly what was sent, and 210 are higher.
Another 985 successful calls are to functions without an answer.

`clarity prove` was tried on 28 simple properties of the bank example and seven of these contracts, written down before it was. It proved 17,
and broke 9 with calls that the official VM confirms. For 2 it doesn't know.

In a second trial, others wrote 64 properties without knowing the tool: 40 for ten contracts drawn at random, and 24 for two larger systems.
It now proves 24 and breaks 13. For 23 it doesn't know, and one contract with 4 doesn't load. No answer contradicts what the authors expected.
The tool was improved after the first run, which answered 26 of them, so expect less on your own contracts.

A third trial took twelve other projects and 64 new properties, among them sums and tests, and was run once, without improving the tool for it:
it proved 19 and broke 7. For 34 it didn't know, and one contract with 4 doesn't load. No answer contradicts what the authors expected.

Of the 41 properties that it proved in the first two trials, Lean [confirms](guide.md#have-lean-check-the-answer) 37. The other four are in
two projects: one is too large, and the other can't be deployed in the model without a contract of the chain itself.

## What `clarity prove` takes for granted

If Lean confirms an answer, only the first point is left, and what the theorem itself says. It covers calls from any sender except the
project's own contracts, which can't send transactions, and contracts outside the project that are deployed after it. It says nothing of
calls and blocks between the deployments of the project's contracts, or of another order. For these, there is only what `clarity prove` says.

- What the model does is what the VM does, apart from the differences below.
- `Clarity.Explore` lists every way in which a function can end, and `Clarity.Prove` refutes only what can't be. Neither is proven. Both are
  tested: see [development](development.md).
- The contracts of the project are deployed as they are, each after those that it calls. There may be calls and blocks in
  between. Nobody can act as one of them from outside.
- A contract outside the project may do anything that a contract can. It can only change the project's storage and tokens by calling
  its public functions.
- Block heights and time never go back, and stay below 2^64, as the VM stores them.
- A sum over a map changes with each write by as much as the entry that is written, and no two entries are more than the sum.
- A `test-` property is run by an account or a contract outside the project. What the project's contracts do when they call each other is only
  covered by `any-call`, which starts with a call from outside.

## Known differences from the VM

*The model goes on where the VM aborts. A proof about every run still holds, but the model can show a success that the VM refuses:*

- A function that runs again while it is still running, through another contract. (A direct call to itself through a trait does abort.)
- Functions of a stacking contract that the network has retired, such as `pox-3`, unless they are read-only. The VM aborts.
- Cost and call-stack limits. The model only has a call depth.
- `contract-of` a contract that doesn't exist.
- A call through a trait that returns a contract, if one side says that it is of a trait and the other that it's of another one or a
  plain principal.
- A Clarity 1 contract that is given a contract by a newer one. The VM still checks it against the newer contract's trait, which can ask
  for more.
- Storing a list that fits its declared type, but that the VM still counts as longer, or as a list of longer items. That takes a list
  from `filter` or `replace-at?`, returned by a `fold` over an empty list.
- A call at deployment to a contract that a constant names, which the VM allows only later.
- STX movements that add up to more than 128 bits, which is more than all STX many times over.

*The model has no answer (`stuck`), or refuses the contract:*

- `replace-at?` on a list, with an item that isn't like any in the list. The VM decides by the list's declared type.
- A call with the wrong number of arguments, or to a function that doesn't exist or is private. The VM aborts.
- Values of `define-fungible-token`'s maximum supply that depend on the state.
- A call through a trait if the world lacks the contract that defines the trait, unless the contract called has `impl-trait` for it.
- One variable name that stands for several traits in the same function, or for a trait that only another contract's result tells.
- Tuples with different fields, from `if` or `default-to`, that are stored, compared, put into a list or given to a function, or that a function
  returns whose name is in one of the project's traits.
- `map` over several sequences, `at-block`, and `from-consensus-buff?` for principals and tuples while a contract is deployed. They worked otherwise in earlier epochs.
- `from-consensus-buff?` for a tuple with a field that the type doesn't have, if that field holds a list of unlike items or over
  100,000 bytes. The VM drops the field, but may refuse it first.

*Other differences:*

- Each contract's own address says which network it is on, and `is-in-regtest` is false. Only the testnet side of `is-in-mainnet`
  and `chain-id` was compared, since the simulator has no other.
- The simulator's tenure and burn heights rise together, so a mix-up of the two would go unnoticed.
- **More than 2^128 units of a token moved in one transaction.** The VM adds up movements per public call and per `as-contract?`, and
  drops those of a call that fails. The model adds up the whole transaction, and doesn't check when an `as-contract?` ends. So one can
  abort where the other succeeds, and a theorem that such a call never succeeds, or a rule about a whole chain, could be false. This takes single amounts near 2^127.
- In epoch 3.3, a deployment that both sends and burns STX under an allowance fails. The model follows later epochs.
- Stacking itself isn't modelled. An STX balance is what the account can spend; what it has locked is given by the state, and doesn't change.
- `get-block-info?` counts tenures on mainnet, and only the testnet side was compared. The simulator can't say what a block's miner
  spent, except for the first block, and has no sponsored transactions.
- Fees and post-conditions of a transaction aren't modelled.
- A later network upgrade may change how deployed contracts run. The comparison has to be rerun for each one.
