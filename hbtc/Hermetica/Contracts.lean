import Clarity

/-! The deployed hBTC contracts, read from the recorded mainnet source. -/
namespace Hermetica

clarity_contract Blacklist from "contracts/mainnet/blacklist-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.blacklist-v1" version 4
clarity_contract Hq from "contracts/mainnet/hq-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.hq-v1" version 4
clarity_contract Token from "contracts/mainnet/token-hbtc.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.token-hbtc" version 4
clarity_contract Accounts from "contracts/mainnet/state-hbtc-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.state-hbtc-v1" version 4
clarity_contract Reserve from "contracts/mainnet/reserve-hbtc-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.reserve-hbtc-v1" version 4
clarity_contract ReserveFund from "contracts/mainnet/reserve-fund-hbtc-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.reserve-fund-hbtc-v1" version 4
clarity_contract Controller from "contracts/mainnet/controller-hbtc-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.controller-hbtc-v1" version 4
clarity_contract Vault from "contracts/mainnet/vault-hbtc-v1-2.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.vault-hbtc-v1-2" version 4
clarity_contract Sbtc from "contracts/mainnet/sbtc-token.clar" at "SM3VDXK3WZZSA84XXFKAFAF15NNZX32CTSG82JFQ4.sbtc-token" version 3
clarity_contract FeeCollector from "contracts/mainnet/fee-collector-hbtc-v1.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.fee-collector-hbtc-v1" version 4
clarity_contract SbtcWithdrawal from "contracts/mainnet/sbtc-withdrawal.clar" at "SM3VDXK3WZZSA84XXFKAFAF15NNZX32CTSG82JFQ4.sbtc-withdrawal" version 3
clarity_contract SbtcRegistry from "contracts/mainnet/sbtc-registry.clar" at "SM3VDXK3WZZSA84XXFKAFAF15NNZX32CTSG82JFQ4.sbtc-registry" version 3
clarity_contract FtTrait from "contracts/mainnet/sip-010-trait.clar" at "SP1S1HSFH0SQQGWKB69EYFNY0B1MHRMGXR3J1FH4D.sip-010-trait" version 4

clarity_world hbtc := [Controller, Accounts, Hq, Reserve, ReserveFund, Token, Sbtc, Vault, Blacklist, FeeCollector,
  SbtcWithdrawal, SbtcRegistry, FtTrait]


end Hermetica
