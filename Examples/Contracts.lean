import Clarity

/-! The example contracts, read from their source when Lean compiles this file. -/
namespace Examples

clarity_contract Coin from "Examples/coin.clar" at "SP000000000000000000002Q6VF78.coin" version 4
clarity_contract Bank from "Examples/bank.clar" at "SP000000000000000000002Q6VF78.bank" version 4
clarity_contract Owned from "Examples/owned.clar" at "SP000000000000000000002Q6VF78.owned" version 4
clarity_contract Split from "Examples/split.clar" at "SP000000000000000000002Q6VF78.split" version 4
clarity_contract Market from "Examples/market.clar" at "SP000000000000000000002Q6VF78.market" version 4
clarity_world world := [Coin, Bank, Owned, Split, Market]

end Examples
