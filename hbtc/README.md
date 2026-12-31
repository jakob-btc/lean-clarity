# hBTC, proved with lean-clarity

Proofs about Hermetica's hBTC contracts as deployed on Stacks mainnet. This is a separate Lean project that uses the
[lean-clarity](../README.md) library, and its largest example.

## What is proved

The statements on accounting are in [`Hermetica/Transactions.lean`](Hermetica/Transactions.lean), those on claims in
[`Always.lean`](Hermetica/Always.lean) and [`Covered.lean`](Hermetica/Covered.lean), and the last four each in the file named. They hold for every state whose
storage has its declared types, as it always does on chain, every amount, and every caller, whether a user or a contract such as a multisig.
Properties 6 to 8, 12 and 14 to 17 have further assumptions, listed below the table.

| Property | What it says (1 to 5 and 9 to 13: if the call succeeds) |
| --- | --- |
| **1. Covered loss** (`log_reward_covered_call`) | This covers a loss, or a gain too small to pay the management fee, that the reserve fund can make up. Net assets, share supply and share price are unchanged. The fee is booked in full, and the reserve fund pays exactly the shortfall, pending amounts first. |
| **2. Rewards and losses** (`log_reward_call`) | The caller is a rewarder. A profit raises net assets by the reward less fees and the reserve fund's share. If the fund can't cover a loss plus the management fee, or the part of the fee a small gain doesn't pay, they fall by exactly the uncovered part. |
| **3. Deposits** (`deposit_call`) | The exact share price does not fall, if shares existed before. The caller's sBTC goes to the reserve, and the shares are the deposit's value at the exact price, rounded down. |
| **4. Funding claims** (`fund_claim_call`, `fund_claim_many_call`) | The exact share price does not fall, if shares remain. Each claim is funded once, at the displayed price rounded down, and its shares are burned. The caller is a manager, or the claim has cooled down (`fund-claim` only). |
| **5. Round trip** (`round_trip_call`) | A claim for a deposit's shares, funded by `fund-claim` while net assets and supply are as the deposit left them, are worth no more than the deposit, if shares existed before it. This is about one claim, not a deposit split over several. |
| **6. Claims are covered** (`covered_always`) | From any state in which this vault has no claims yet, and after any calls by anyone, with any arguments: the vault's spendable sBTC covers all funded claims together, fees included, and its hBTC covers all claims still waiting. |
| **7. Batches** (`redeem_many`) | Each entry of `redeem-many` either pays its claim, or returns an error and changes nothing. |
| **8. Access** (`access`, `complete`, [`Callers.lean`](Hermetica/Callers.lean)) | The caller is one that the access table, `table` in [`Access.lean`](Hermetica/Access.lean), allows. Any call, successful or not, changes at most the parts of storage that the table lists. All 130 public functions of the nine contracts are in it. Four of them call a token that their caller names, and are covered for the tokens in the model only (see below). |
| **9. Solvency** (`update_state_call`) | After any accounting update, pending fees and pending reserve amounts together do not exceed total assets. |
| **10. Settling** (`settle_pending_call`) | The caller is a manager. The fee collector and reserve fund receive exactly what was pending, out of the reserve. Nothing is left pending. Net assets, share supply and share price are unchanged. |
| **11. Price limit** (`update_state_call`, `rewards_apart`) | While shares exist, an accounting update moves the displayed share price by at most the deviation limit, rounded down to whole basis points. Two `log-reward` calls are at least one update window apart, if that setting is unchanged and the recorded time of the last reward has not gone back in between. |
| **12. Paid once** (`redeem`, `redeem_peg_out`, `redeem_peg_out_many`, `paid_once`) | A funded claim that has cooled down pays its user the recorded amount less the fee, and the fee collector the fee. The claim is then gone: no later call can pay or cancel it. |
| **13. Books match tokens** (`Deposited`, `Funded`, `Settled`) | Depositing, funding claims and settling change the reserve's sBTC by exactly as much as total assets. |
| **14. Time locks** (`time_locks`, `a_days_notice`, [`Timelocks.lean`](Hermetica/Timelocks.lean)) | The owner, the roles, the waiting time itself, 13 numeric settings and the lists of assets and external addresses change only to what the owner requested, and only once the waiting time is over. So whatever isn't requested now is still the same at any time in the next 24 hours, whatever anyone calls. For the owner and the roles, [`Notice.lean`](Hermetica/Notice.lean) also covers calls to any other contract, now or later (`owner_stays`, `role_stays`), if the waiting time, and one that is asked for, is at least a day at the start. |
| **15. Reserve funds** (`reserve_funds`, `reserve_funds_over_time`, [`Reserves.lean`](Hermetica/Reserves.lean)) | The sBTC of the reserve and the reserve fund only leaves them in payments to holders of the protocol role, and by property 8 only a holder can call their `transfer`. In any 24 hours, those are addresses that held the role at the start, or for which it was already requested. |
| **16. Cap on losses** (`loss_cap`, `loss_cap_today`, [`Losses.lean`](Hermetica/Losses.lean)) | Only logging a reward or loss can lower the displayed share price, each time by at most the deviation limit plus one basis point for rounding. No two are closer together than the update window. So over a time shorter than one window the price falls by no more than that once, and over several windows the bound multiplies. |
| **17. Redeeming** (`redeemable`, `redeemable_always`, [`Redeemable.lean`](Hermetica/Redeemable.lean)) | Anyone can redeem a funded claim that has cooled down, and the call succeeds, if redemptions are on and the claim's user isn't blacklisted. This holds in every state that calls can lead to from one without claims, under the assumptions below. |

Properties 6 to 8, 12 and 14 to 17 share one assumption about four functions: `transfer` of the reserve and the reserve fund, the fee collector's `withdraw`,
and `request-asset-add`. They call a token contract that their caller names. What is proved covers these
calls if that token is one of the twelve contracts in the model, such as sBTC. Any other token runs its own code, which the proofs
leave out. Anyone can start such a call: the three that move tokens ask the token for a balance before they check that it is an
approved asset. If it isn't, the call fails and the network undoes everything it did, but that isn't proved here.

### Where the history starts

On mainnet, this vault made its first claim in block 7,445,970, and the history that properties 6 and 17 are about starts just before it. The
other contracts are over a million blocks older. Two earlier vaults had used them by then, along with the same counter for claims, and the
second lost the protocol role in block 7,445,784. So for mainnet, use `covered_always` and `redeemable_always`: they start from any state in
which this vault has no claims, whatever happened before. `redeemable_always` also needs that no exit fee is above 2% there, and that no
higher one is requested. The contract for settings refuses that, but the proof doesn't cover the calls before the start.

The theorems that end in `_from_deployment` are about these contracts deployed one after the other to an empty chain, without other vaults.
They show that the assumptions can be met, not what happened on mainnet.

### Assumptions

Properties 6, 7, 12 and 17 also assume:

- **Only the vault's own code acts as the vault**, which the network ensures.
- **Holders of the protocol role don't misuse it.** A holder that isn't one of the nine contracts never calls `update-state`,
  `increment-claim-id`, `mint-for-protocol` or `burn-for-protocol` itself. The two trading contracts that hold the role today don't,
  according to their source, which we read but didn't check in Lean. Nor did `zest-interface-hbtc-v1`, which held it until block
  9,471,597. The owner could give the role to another contract.
- **sBTC's own protocol never lowers the vault's spendable sBTC.** It could, since it can burn and lock anyone's. What it does to
  other accounts, or mints to the vault, is covered (`History.elsewhere`), and so are sBTC's `transfer`, `transfer-many` and
  withdrawals by users. Changes made by sBTC's own protocol are assumed to keep the declared types of storage, as the
  network ensures. Properties 15 and 17 treat users' calls to sBTC as changes from outside too, and
  [`DirectSbtc.lean`](Hermetica/DirectSbtc.lean) proves that these never lower the reserves' or the vault's sBTC.

The others assume part of that, and a little more:

- **Property 15** assumes that only the reserves' own code acts as the reserves, and that sBTC's protocol doesn't lower their sBTC. It is about
  sBTC only: hBTC or another token that a reserve holds isn't covered. Where the funds go after a payment is up to the contracts with the
  protocol role.
- **Property 16** assumes the same of the protocol role's holders as property 6, and that some shares exist all along. `loss_cap` is about
  any period in which the deviation limit stays at or below a number, and the update window at or above one: the owner can change both, with
  notice. `loss_cap_today` takes today's settings, for the next 24 hours, if no change to either is requested.
- **Property 17** spells out "redemptions are on" and "isn't blacklisted" in `CanRedeem`. The protocol, the vault and redemptions must all be
  switched on. It also assumes that no sum of sBTC reaches 2^128 sats, far more than all bitcoin.

The *displayed* price is what `get-share-price` returns, rounded down to eight decimals (`price_is_share_price`). The
*exact* price is net assets divided by shares, without rounding.

[`Tokens.lean`](Hermetica/Tokens.lean) proves that sBTC and hBTC are correct standard tokens: a transfer moves exactly the given amount or
changes nothing, and only the sender can make it, as the signer or the direct caller.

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

- That the calls succeed, other than `redeem` (property 17). They can be refused, for example when transfers are off or the reserve is short.
- When calls are refused, beyond the conditions listed above. The statements don't mention the deposit cap and minimum, the
  maximum reward, the blacklist or the pause switches, other than in property 17.
- That the recorded time of the last reward never goes back, beyond what property 16 assumes. In the source, only `update-state` writes it, using the block time.
- That every setting has a time lock. An asset's slippage limit, the deposit cap, users' own exit fees and the pause switches, among others, change at once.
- Under which other conditions a permitted caller's call goes through, such as a pause switch or a time lock.
- That a claim gets funded, or that a funded one is redeemed by `redeem-many` or a withdrawal to Bitcoin. Property 17 is about `redeem`.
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
  `Call`, `History`), and for the last four `Timeline`, `Rules`, `Elsewhere`, `Timed`, `value`, `pending`, `notice`, `TimedStep`, `FeesCapped`,
  `Payment`, `Moves`, `LossesUpTo`, `Sound`, `CanRedeem`, `NotListed`, `gated`, `claimRules`, `reserveRules`, `lossRules` and `shareRules`. In `Notice.lean` they are `owner`, `nextOwner`, `role`, `roleAsked` and `Day`. Read these.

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
