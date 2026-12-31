# lean-clarity

[![check](https://github.com/jakob-btc/lean-clarity/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/jakob-btc/lean-clarity/actions/workflows/check.yml)

Machine-checked proofs about [Clarity](https://docs.stacks.co/reference/clarity) smart contracts, in [Lean 4](https://lean-lang.org).

Tests try some inputs. A proof covers all of them: every amount, every caller, and any number of transactions. lean-clarity runs your
`.clar` files, unchanged, in a model of Clarity written in Lean, and lets you prove what they can and can't do. If a change to a
contract breaks a proved property, the build fails.

- **Parser and interpreter** for Clarity 1 to 7, with every built-in function.
- **Answers without writing proofs**: `clarity check Clarinet.toml` says who can call each public function of your project,
  whose money it can move and what it can change, and [where to look first](docs/guide.md#look-at-your-contracts-first).
- **Three experimental commands**, also without writing proofs: `clarity explore` lists [every way a function can
  end](docs/guide.md#see-every-way-a-function-can-end), `clarity post-conditions` [suggests
  post-conditions](docs/guide.md#suggest-post-conditions), and `clarity prove` tries to [prove or break a property written in
  Clarity](docs/guide.md#try-to-prove-a-property-without-lean). These programs are tested, not proven, but Lean can
  [check what `clarity prove` proves](docs/guide.md#have-lean-check-the-answer).
- **Proof tactics** that run a contract on unknown inputs and split on every way it can end.
- **Tested against the official VM.** Thousands of calls, to hand-written and to randomly generated contracts, are recorded with the
  Clarinet SDK, replayed in Lean, and must match.

> **Status: 0.5.** That the model matches the VM is tested, not proved. Read [what you have to
> trust](docs/model.md#what-you-have-to-trust) and the [known differences](docs/model.md#known-differences-from-the-vm) before you
> rely on a result.

## Example

[`bank.clar`](Examples/bank.clar) holds coins for its users. Load the contracts, then state what must be true:

```lean
clarity_contract Coin from "Examples/coin.clar" at "SP000000000000000000002Q6VF78.coin" version 4
clarity_contract Bank from "Examples/bank.clar" at "SP000000000000000000002Q6VF78.bank" version 4
clarity_world world := [Coin, Bank]

/-- While the bank is solvent, a user can withdraw any amount above zero, up to what they are owed, and receives it. -/
theorem can_withdraw {s : State} (h : Solvent s) (hb : Balanced s) (user : Principal) (hu : user ≠ bank) (a : Nat) (h0 : 0 < a)
    (ha : a ≤ owed s user) :
    let r := (transact world 20 user bank "withdraw" [.uint a] s).result s
    r.1 = some (.ok (.bool true)) ∧ coins r.2 user = coins s user + a ∧ owed r.2 user = owed s user - a := by
  …
```

`Balanced` says that no token has more in its accounts than its supply; the library proves that no contract can break it. A second
theorem, `always_solvent`, shows that a solvent bank stays solvent after any calls by any user or other contract, in any order.
[`Examples/Bank.lean`](Examples/Bank.lean) proves both in about 250 lines.

| More examples | What is proved |
| --- | --- |
| [Market](Examples/Market.lean) | A buyer pays the seller the listed price in the same call, and every item for sale is there to be sold |
| [Coin](Examples/Coin.lean) | A token meets the library's specification of a correct standard token (SIP-010), which the bank's proofs then use |
| [Split](Examples/Split.lean) | Paying two people through a contract never takes the bank's coins, unless the bank itself calls it |
| [Vault](Examples/Vault.lean) | A vault always holds at least the total that it has recorded for its users, whatever anyone and any other contract calls |
| [New bank](Examples/NewBank.lean) | The bank always holds its total, also if the coin was in use for years before the bank was deployed |
| [Settings](Examples/Settings.lean) | Once frozen, a fee never changes again, and before that never without a day's notice, whatever anyone calls |
| [Mint](Examples/Mint.lean) | Nobody can create coins of a token unless its owner or someone on its list of minters takes part, whatever other contracts there are |
| [Owned](Examples/Owned.lean) | Only the owner can change a setting, in two lines of proof |
| [hBTC](hbtc/README.md) | Seventeen properties of the live Hermetica Bitcoin vault of nine contracts, such as: its funds cover every funded claim, under stated assumptions |

## Get started

On Mac or Linux, in the folder of a Clarinet project:

```bash
curl -fsSL "https://github.com/jakob-btc/lean-clarity/releases/latest/download/clarity-$(uname -s)-$(uname -m).tar.gz" | tar xz clarity
./clarity check Clarinet.toml
```

There is also a [GitHub Action](docs/guide.md#install). To write proofs, [install Lean](https://lean-lang.org/install/) and follow the
[guide](docs/guide.md). To check this repository's own proofs, with Docker and Python 3, clone it and run `scripts/check.sh`.

## Documentation

- [Guide](docs/guide.md): set up a project, write proofs, and compare the model with your contracts
- [The model](docs/model.md): what is supported, what you have to trust, and known differences from the VM
- [Development](docs/development.md): checks, the comparison with the VM, and the repository's layout
- [Contributing](CONTRIBUTING.md) and [reporting a security problem](SECURITY.md)

## Licence

[Apache 2.0](LICENSE), except for the contracts in `hbtc/contracts/`: those are Hermetica's, under the
[Business Source License 1.1](hbtc/contracts/LICENSE).
