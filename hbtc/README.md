# hBTC, proved with lean-clarity

Proofs about Hermetica's hBTC contracts as deployed on Stacks mainnet. This is a separate Lean project that uses the
[lean-clarity](../README.md) library, and its largest example.

## What is proved

The statements on accounting are in [`Hermetica/Transactions.lean`](Hermetica/Transactions.lean), and those on claims in
[`Always.lean`](Hermetica/Always.lean) and [`Covered.lean`](Hermetica/Covered.lean). They hold for every state whose
storage has its declared types, as it always does on chain, every amount, and every caller, whether a user or a contract such as a multisig.
Property 6 and the ones that build on it have further assumptions, listed below the table.

| Property | If the call succeeds |
| --- | --- |
| **1. Covered loss** (`log_reward_covered_call`) | This covers a loss, or a gain too small to pay the management fee, that the reserve fund can make up. Net assets, share supply and share price are unchanged. The fee is booked in full, and the reserve fund pays exactly the shortfall, pending amounts first. |
| **2. Rewards and losses** (`log_reward_call`) | The caller is a rewarder. A profit raises net assets by the reward less fees and the reserve fund's share. If the fund can't cover a loss plus the management fee, or the part of the fee a small gain doesn't pay, they fall by exactly the uncovered part. |
| **3. Deposits** (`deposit_call`) | The exact share price does not fall, if shares existed before. The caller's sBTC goes to the reserve, and the shares are the deposit's value at the exact price, rounded down. |
| **4. Funding claims** (`fund_claim_call`, `fund_claim_many_call`) | The exact share price does not fall, if shares remain. Each claim is funded once, at the displayed price rounded down, and its shares are burned. The caller is a manager, or the claim has cooled down (`fund-claim` only). |
| **5. Round trip** (`round_trip_call`) | A claim for a deposit's shares, funded by `fund-claim` while net assets and supply are as the deposit left them, are worth no more than the deposit, if shares existed before it. This is about one claim, not a deposit split over several. |
| **6. Claims are covered** (`covered_always`, `covered_from_deployment`) | From any state without claims, such as at deployment, and after any calls by anyone, with any arguments: the vault's spendable sBTC covers all funded claims together, fees included, and its hBTC covers all claims still waiting. |
| **7. Batches** (`redeem_many`) | Each entry of `redeem-many` either pays its claim, or returns an error and changes nothing. |
| **8. Access** (`access`, `complete`, [`Callers.lean`](Hermetica/Callers.lean)) | The caller is one that the access table, `table` in [`Access.lean`](Hermetica/Access.lean), allows. Any call, successful or not, changes at most the parts of storage that the table lists. All 130 public functions of the nine contracts are in it. Four of them call a token that their caller names, and are covered for the tokens in the model only (see below). |
| **9. Solvency** (`update_state_call`) | After any accounting update, pending fees and pending reserve amounts together do not exceed total assets. |
| **10. Settling** (`settle_pending_call`) | The caller is a manager. The fee collector and reserve fund receive exactly what was pending, out of the reserve. Nothing is left pending. Net assets, share supply and share price are unchanged. |
| **11. Price limit** (`update_state_call`, `rewards_apart`) | While shares exist, an accounting update moves the displayed share price by at most the deviation limit, rounded down to whole basis points. Two `log-reward` calls are at least one update window apart, if that setting is unchanged and the recorded time of the last reward has not gone back in between. |
| **12. Paid once** (`redeem`, `redeem_peg_out`, `redeem_peg_out_many`, `paid_once`) | A funded claim that has cooled down pays its user the recorded amount less the fee, and the fee collector the fee. The claim is then gone: no later call can pay or cancel it. |
| **13. Books match tokens** (`Deposited`, `Funded`, `Settled`) | Depositing, funding claims and settling change the reserve's sBTC by exactly as much as total assets. |

Properties 6, 7, 8 and 12 share one assumption about four functions: `transfer` of the reserve and the reserve fund, the fee collector's `withdraw`,
and `request-asset-add`. They call a token contract that their caller names. What is proved covers these
calls if that token is one of the twelve contracts in the model, such as sBTC. Any other token runs its own code, which the proofs
leave out. Anyone can start such a call: the three that move tokens ask the token for a balance before they check that it is an
approved asset. If it isn't, the call fails and the network undoes everything it did, but that isn't proved here.

Properties 6, 7 and 12 also assume:

- **Only the vault's own code acts as the vault**, which the network ensures.
- **Holders of the protocol role don't misuse it.** A holder that isn't one of the nine contracts never calls `update-state`,
  `increment-claim-id`, `mint-for-protocol` or `burn-for-protocol` itself. The two trading contracts that hold the role today don't,
  according to their source, which we read but didn't check in Lean. The owner could give the role to another contract.
- **sBTC's own protocol never lowers the vault's spendable sBTC.** It could, since it can burn and lock anyone's. What it does to
  other accounts, or mints to the vault, is covered (`History.elsewhere`), and so are sBTC's `transfer`, `transfer-many` and
  withdrawals by users. Such a change from outside is assumed to keep the declared types of storage, as the network ensures.

The *displayed* price is what `get-share-price` returns, rounded down to eight decimals (`price_is_share_price`). The
*exact* price is net assets divided by shares, without rounding.

Each statement also says what stays the same: other contract variables, token balances, roles and map entries.
Otherwise the call returns an error or aborts. For settling, rewards and deposits, the `…_transaction` theorems say the same of what
a user's transaction leaves behind: a failed one changes nothing. The proofs also show that the model always has an answer
for these calls, so an unsupported feature can't make a theorem true by accident.

### When few shares are left

Rounding favours the holders who stay. Funding leaves behind at most one sat per claim, plus one per 100,000,000 shares
funded (`rounding_left`): about 100 sats for 100 hBTC. That matters once few shares are left, in three ways. All
three are known and accepted, and each is a worked example in `Hermetica/Transactions.lean`.

- **Funding every last share can leave those sats.** They stay in net assets and go to the next depositor. This is why
  properties 4 and 5 ask for shares to exist.
- **Funding can be refused.** If only a few shares would remain, the leftover sats can lift their price past the deviation
  limit. The contract then refuses to fund the claim, and it stays open. With 100 sats left over and a limit of 7 basis
  points, that means fewer than about 125,000 shares (0.00125 hBTC).
- **A small first deposit can be refused.** After the last share is gone, the next deposit starts at a price of 1. If it is so
  small that the leftover sats lift its price past the limit, the contract refuses it. A larger deposit goes through.

## What is not proved

- That the calls succeed. They can be refused, for example when transfers are off or the reserve is short.
- When calls are refused, beyond the conditions listed above. The statements don't mention the deposit cap and minimum, the
  maximum reward, the blacklist or the pause switches.
- That the recorded time of the last reward never goes back. In the source, only `update-state` writes it, using the block time.
- Under which other conditions a permitted caller's call goes through, such as a pause switch or a time lock.
- That a claim gets funded, or that a covered claim can be redeemed: the blacklist and the pause switches can stop it.
- What a claim is worth after the exit fee. Property 5 is about its value before the fee.
- That the reserve's sBTC equals total assets. Property 13 says they change together in those calls; trading moves assets elsewhere,
  and rewards are recorded as reported.
- Which events are emitted.
- Anything else about other contracts, prices off chain, or who holds the keys.
- That the model equals the VM. That is tested, not proved (next section).

## What you have to trust

Everything the [library](../docs/model.md#what-you-have-to-trust) asks you to trust, and:

- **The source.** `hbtc/scripts/fetch_contracts.py` compares the contracts with SHA-256 hashes recorded when they were fetched
  from one public API. It downloads the sBTC contracts, which aren't kept here.
- **The definitions** in the theorems: `Typed`, `price`, `netAssets`, `PriceKept`, `Within`, and what each property concludes
  (`Settled`, `LossCovered`, `Rewarded`, `Deposited`, `Funded`, `Updated`, `ClaimsCovered`, `PaidOutClaim`, `Withdrawn`,
  `Call`, `History`). Read these.

The theorems hold for any call depth from 12, and many from less. The proved calls never re-enter a function.

## Running it

From the repository root:

```bash
hbtc/scripts/fetch_contracts.py
LEAN_DIR=hbtc scripts/lean.sh lake build
```

This records random calls, and one of every refusal we could provoke, on the official VM and replays them in Lean. It
needs the Clarinet SDK, as the library's comparison does: `npm ci --ignore-scripts --prefix harness` installs it. It also fails if the calls miss a branch of any function that a
property involves; `harness/unreached.json` lists the branches we believe can't be reached, and why.

```bash
hbtc/scripts/compare.sh
```

This plants bugs in copies of the contracts, and checks that each breaks a proof:

```bash
hbtc/scripts/mutants.py
```

## Layout

| Path | Contents |
| --- | --- |
| `Hermetica/` | The contracts, what a well-formed state is, reusable specifications, and the properties |
| `contracts/mainnet/` | Deployed source, with contract IDs, heights and hashes in `manifest.json` |
| `harness/`, `scripts/` | The comparison with the VM, fetching the source, and planting bugs |

The proofs are under [Apache 2.0](../LICENSE), like the library. The contracts in `contracts/` are Hermetica's, under the
[Business Source License 1.1](contracts/LICENSE). The sBTC contracts belong to the sBTC project, and are downloaded.
