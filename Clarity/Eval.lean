import Clarity.Builtins

/-!
# The interpreter

`eval` follows the official VM (stacks-core, `clarity/src/vm`). It is structurally recursive on the
expression. Calls go through a handler indexed by the remaining call depth, which is the only thing
that can run out: Clarity has no loops or recursion.

Every run ends in one of four ways:
* `ok`: a value;
* `ret`: an early return, on its way to the enclosing function;
* `abort`: a runtime error that ends the whole transaction, such as an overflow or `unwrap-panic`;
* `stuck`: the model has nothing to say (depth ran out, ill-typed program).

Theorems must rule out `stuck`; otherwise "if the call succeeds" could hold for no real reason.
-/
namespace Clarity

/-- What the blockchain can tell a contract about itself. Theorems hold whatever it says. -/
structure Chain where
  /-- About the Stacks block of some height. -/
  time : Nat → Nat := fun _ => 0
  headerHash : Nat → List Nat := fun _ => []
  idHeaderHash : Nat → List Nat := fun _ => []
  /-- About its tenure. -/
  tenureTime : Nat → Nat := fun _ => 0
  vrfSeed : Nat → List Nat := fun _ => []
  burnHash : Nat → List Nat := fun _ => []
  miner : Nat → Principal := fun _ => .standard 0
  spendWinner : Nat → Nat := fun _ => 0
  spendTotal : Nat → Nat := fun _ => 0
  reward : Nat → Option Nat := fun _ => none
  /-- The height of the first Stacks block of a tenure, by the tenure's height. -/
  tenureStart : Nat → Option Nat := fun _ => none
  /-- About a Bitcoin block: its hash; and the addresses that got its rewards, as hash and version, with the amount for each. -/
  burnHeader : Nat → Option (List Nat) := fun _ => none
  pox : Nat → Option (List (List Nat × List Nat) × Nat) := fun _ => none
  /-- The hash of a contract's source. -/
  contractHash : Principal → Option (List Nat) := fun _ => none
  /-- STX that an account has locked for stacking, and the Bitcoin height that unlocks them. -/
  locked : Principal → Nat := fun _ => 0
  unlockHeight : Principal → Nat := fun _ => 0
  /-- The account that pays the transaction's fee, if it isn't the sender. -/
  sponsor : Option Principal := none

structure State where
  var : Principal → String → Option Value
  map : Principal → String → Value → Option Value
  /-- Token balances: contract, token, owner. -/
  ft : Principal → String → Principal → Nat
  supply : Principal → String → Nat
  /-- Owner of a non-fungible token, by contract, token and identifier. -/
  nft : Principal → String → Value → Option Principal := fun _ _ _ => none
  /-- Unlocked STX, in millionths. -/
  stx : Principal → Nat := fun _ => 0
  /-- All the STX there are, which only a burn changes here. -/
  stxSupply : Nat := 0
  /-- Tokens that left an owner since the innermost open `as-contract?` or `restrict-assets?`: owner, contract, token, amount. -/
  moved : List (Principal × Principal × String × Nat)
  /-- The same for non-fungible tokens, with the identifier, and for STX. -/
  nftMoved : List (Principal × Principal × String × Value) := []
  stxMoved : List (Principal × Nat) := []
  events : List Value
  time : Nat
  height : Nat
  burnHeight : Nat
  tenureHeight : Nat := 0
  chain : Chain := {}

structure Ctx where
  sender : Principal
  caller : Principal
  self : Principal

inductive Stuck where
  /-- Calls go deeper than allowed for. -/
  | depth
  /-- The types are wrong, which the VM's type checker rules out, or something isn't there, for which the VM aborts. -/
  | illTyped (what : String)
  /-- The VM has an answer here, and the model doesn't know which. -/
  | noAnswer (what : String)
deriving Repr, DecidableEq

inductive Out (α : Type) where
  | ok (a : α) (s : State)
  | ret (v : Value) (s : State)
  | abort (e : Err) (s : State)
  | stuck (why : Stuck)

def Out.bind {α β : Type} (x : Out α) (f : α → State → Out β) : Out β :=
  match x with
  | .ok a s => f a s
  | .ret v s => .ret v s
  | .abort e s => .abort e s
  | .stuck w => .stuck w

namespace State

def setVar (s : State) (c : Principal) (n : String) (v : Value) : State :=
  { s with var := fun c' n' => if c' = c ∧ n' = n then some v else s.var c' n' }

def setMap (s : State) (c : Principal) (n : String) (k : Value) (v : Option Value) : State :=
  { s with map := fun c' n' k' => if c' = c ∧ n' = n ∧ k' = k then v else s.map c' n' k' }

def setFt (s : State) (c : Principal) (t : String) (p : Principal) (a : Nat) : State :=
  { s with ft := fun c' t' p' => if c' = c ∧ t' = t ∧ p' = p then a else s.ft c' t' p' }

def setSupply (s : State) (c : Principal) (t : String) (a : Nat) : State :=
  { s with supply := fun c' t' => if c' = c ∧ t' = t then a else s.supply c' t' }

def setNft (s : State) (c : Principal) (t : String) (i : Value) (o : Option Principal) : State :=
  { s with nft := fun c' t' i' => if c' = c ∧ t' = t ∧ i' = i then o else s.nft c' t' i' }

def setStx (s : State) (p : Principal) (a : Nat) : State :=
  { s with stx := fun p' => if p' = p then a else s.stx p' }

def setStxSupply (s : State) (a : Nat) : State := { s with stxSupply := a }

def move (s : State) (owner c : Principal) (t : String) (a : Nat) : State :=
  { s with moved := (owner, c, t, a) :: s.moved }

def moveNft (s : State) (owner c : Principal) (t : String) (i : Value) : State :=
  { s with nftMoved := (owner, c, t, i) :: s.nftMoved }

def moveStx (s : State) (owner : Principal) (a : Nat) : State := { s with stxMoved := (owner, a) :: s.stxMoved }

def log (s : State) (v : Value) : State := { s with events := v :: s.events }

def clearMoved (s : State) : State := { s with moved := [], nftMoved := [], stxMoved := [] }

/-- Add what had moved by the time of `t`. -/
def addMoved (s t : State) : State :=
  { s with moved := s.moved ++ t.moved, nftMoved := s.nftMoved ++ t.nftMoved, stxMoved := s.stxMoved ++ t.stxMoved }

end State

/-- Insert a field, keeping fields sorted and replacing one of the same name. -/
def insertField (n : String) (v : Value) : List (String × Value) → List (String × Value)
  | [] => [(n, v)]
  | (m, u) :: rest =>
    if n = m then (n, v) :: rest
    else if n < m then (n, v) :: (m, u) :: rest
    else (m, u) :: insertField n v rest

def mkFields : List String → List Value → List (String × Value)
  | n :: ns, v :: vs => insertField n v (mkFields ns vs)
  | _, _ => []

def mergeFields : List (String × Value) → List (String × Value) → List (String × Value)
  | base, [] => base
  | base, (n, v) :: rest => mergeFields (insertField n v base) rest

/-! ## Arithmetic: any number of arguments, checked after every step -/

def step (o : Op) (a b : Nat) (s : State) : Out Nat :=
  match o with
  | .add => if a + b ≤ maxUint then .ok (a + b) s else .abort .overflow s
  | .sub => if b ≤ a then .ok (a - b) s else .abort .underflow s
  | .mul => if a * b ≤ maxUint then .ok (a * b) s else .abort .overflow s
  | .div => if b = 0 then .abort .divByZero s else .ok (a / b) s
  | .mod => if b = 0 then .abort .divByZero s else .ok (a % b) s
  | .pow =>
    -- these two take any exponent
    if a = 0 ∧ b ≠ 0 then .ok 0 s
    else if a = 1 then .ok 1 s
    else if 2 ^ 32 ≤ b then .abort .arithmetic s
    -- sooner than working out a number that can't fit
    else if 128 ≤ b then .abort .overflow s
    else if a ^ b ≤ maxUint then .ok (a ^ b) s else .abort .overflow s
  | _ => .stuck (.illTyped "arithmetic")

def arith (o : Op) (acc : Nat) : List Value → State → Out Value
  | [], s => .ok (.uint acc) s
  | .uint b :: rest, s => (step o acc b s).bind fun r s => arith o r rest s
  | _ :: _, _ => .stuck (.illTyped "arithmetic on a non-uint")

def fits (r : Int) (e : Err) (s : State) : Out Int := if minInt ≤ r ∧ r ≤ maxInt then .ok r s else .abort e s

/-- The same for signed numbers. Division rounds towards zero, and a remainder has the sign of `a`. The one quotient that
does not fit, `minInt / -1`, counts as a division by zero, as in the VM. -/
def stepInt (o : Op) (a b : Int) (s : State) : Out Int :=
  match o with
  | .add => fits (a + b) .overflow s
  | .sub => fits (a - b) .underflow s
  | .mul => fits (a * b) .overflow s
  | .div => if b = 0 ∨ a = minInt ∧ b = -1 then .abort .divByZero s else .ok (a.tdiv b) s
  | .mod => if b = 0 ∨ a = minInt ∧ b = -1 then .abort .divByZero s else .ok (a.tmod b) s
  | .pow =>
    if a = 0 ∧ b ≠ 0 then .ok 0 s
    else if a = 1 then .ok 1 s
    else if b = 1 then .ok a s
    else if b < 0 ∨ 2 ^ 32 ≤ b then .abort .arithmetic s
    else if a ≠ -1 ∧ 128 ≤ b then .abort .overflow s
    else fits (a ^ b.toNat) .overflow s
  | _ => .stuck (.illTyped "arithmetic")

def arithInt (o : Op) (acc : Int) : List Value → State → Out Value
  | [], s => .ok (.int acc) s
  | .int b :: rest, s => (stepInt o acc b s).bind fun r s => arithInt o r rest s
  | _ :: _, _ => .stuck (.illTyped "arithmetic on a non-int")

def allEq (a : Value) : List Value → Bool
  | [] => true
  | b :: rest => decide (a = b) && allEq a rest

/-! ## Built-ins -/

/-- Byte-by-byte order; a proper prefix comes first. -/
def bytesLt : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && bytesLt as bs)

/-- Is `a` before `b`? `none` for values without an order, or of different types. -/
def before : Value → Value → Option Bool
  | .uint a, .uint b => some (decide (a < b))
  | .int a, .int b => some (decide (a < b))
  | .buff a, .buff b => some (bytesLt a b)
  | .ascii a, .ascii b | .utf8 a, .utf8 b => some (bytesLt (codePoints a) (codePoints b))
  | _, _ => none

/-- Would a supply of `n` pass the maximum, if there is one? -/
def overCap : Option Nat → Nat → Bool
  | none, _ => false
  | some cap, n => decide (cap < n)

/-- Total amount of one token that `owner` moved. -/
def movedTotal (owner c : Principal) (t : String) : List (Principal × Principal × String × Nat) → Nat
  | [] => 0
  | (o, c', t', a) :: rest =>
    if o = owner ∧ c' = c ∧ t' = t then a + movedTotal owner c t rest else movedTotal owner c t rest

/-- The VM adds up what an owner sends and burns of a token, in 128 bits. Sending the same coins back and forth can pass that. -/
def tooMuchMoved (s : State) (owner c : Principal) (t : String) (a : Nat) : Bool :=
  decide (maxUint < movedTotal owner c t s.moved + a)

/-- What `get-stacks-block-info?` and the like say about the block of height `h`. -/
def Chain.about (c : Chain) (i : BlockInfo) (h : Nat) : Value :=
  match i with
  | .time => .some (.uint (c.time h))
  | .headerHash => .some (.buff (c.headerHash h))
  | .idHeaderHash => .some (.buff (c.idHeaderHash h))
  | .tenureTime => .some (.uint (c.tenureTime h))
  | .vrfSeed => .some (.buff (c.vrfSeed h))
  | .burnHash => .some (.buff (c.burnHash h))
  | .miner => .some (.principal (c.miner h))
  | .spendWinner => .some (.uint (c.spendWinner h))
  | .spendTotal => .some (.uint (c.spendTotal h))
  | .reward => match c.reward h with | some a => .some (.uint a) | none => .none

/-- There is an answer only for blocks before the current one. -/
def aboutBlock (s : State) (i : BlockInfo) (byTenure : Bool) (h : Nat) : Value :=
  if 2 ^ 32 ≤ h then .none else
  match if byTenure = true then s.chain.tenureStart h else some h with
  | some h => if h < s.height then s.chain.about i h else .none
  | none => .none

def evalOp (ctx : Ctx) (o : Op) (args : List Value) (s : State) : Out Value :=
  match o, args with
  | .pure p, vs =>
    match evalPure p vs with
    | .value v => .ok v s
    | .error e => .abort e s
    | .illTyped => .stuck (.illTyped "built-in arguments")
    | .noAnswer what => .stuck (.noAnswer what)
  | .add, .uint a :: r => arith .add a r s
  | .sub, .uint a :: b :: r => arith .sub a (b :: r) s
  | .mul, .uint a :: r => arith .mul a r s
  | .div, .uint a :: r => arith .div a r s
  | .mod, [.uint a, .uint b] => arith .mod a [.uint b] s
  | .pow, [.uint a, .uint b] => arith .pow a [.uint b] s
  | .add, .int a :: r => arithInt .add a r s
  | .sub, .int a :: b :: r => arithInt .sub a (b :: r) s
  | .mul, .int a :: r => arithInt .mul a r s
  | .div, .int a :: r => arithInt .div a r s
  | .mod, [.int a, .int b] => arithInt .mod a [.int b] s
  | .pow, [.int a, .int b] => arithInt .pow a [.int b] s
  -- one argument: its negation
  | .sub, [.uint a] => arith .sub 0 [.uint a] s
  | .sub, [.int a] => arithInt .sub 0 [.int a] s
  | .lt, [.uint a, .uint b] => .ok (.bool (decide (a < b))) s
  | .le, [.uint a, .uint b] => .ok (.bool (decide (a ≤ b))) s
  | .gt, [.uint a, .uint b] => .ok (.bool (decide (b < a))) s
  | .ge, [.uint a, .uint b] => .ok (.bool (decide (b ≤ a))) s
  | .lt, [a, b] => match before a b with | some r => .ok (.bool r) s | none => .stuck (.illTyped "comparison")
  | .gt, [a, b] => match before b a with | some r => .ok (.bool r) s | none => .stuck (.illTyped "comparison")
  | .le, [a, b] => match before b a with | some r => .ok (.bool (!r)) s | none => .stuck (.illTyped "comparison")
  | .ge, [a, b] => match before a b with | some r => .ok (.bool (!r)) s | none => .stuck (.illTyped "comparison")
  | .not, [.bool b] => .ok (.bool (!b)) s
  | .isEq, a :: r => .ok (.bool (allEq a r)) s
  | .mkSome, [v] => .ok (.some v) s
  | .mkOk, [v] => .ok (.ok v) s
  | .mkErr, [v] => .ok (.err v) s
  | .isSome, [.some _] => .ok (.bool true) s
  | .isSome, [.none] => .ok (.bool false) s
  | .isNone, [.some _] => .ok (.bool false) s
  | .isNone, [.none] => .ok (.bool true) s
  | .isOk, [.ok _] => .ok (.bool true) s
  | .isOk, [.err _] => .ok (.bool false) s
  | .isErr, [.ok _] => .ok (.bool false) s
  | .isErr, [.err _] => .ok (.bool true) s
  | .defaultTo, [_, .some v] => .ok v s
  | .defaultTo, [d, .none] => .ok d s
  | .unwrapPanic, [.some v] => .ok v s
  | .unwrapPanic, [.ok v] => .ok v s
  | .unwrapPanic, [.none] => .abort .unwrapPanic s
  | .unwrapPanic, [.err _] => .abort .unwrapPanic s
  | .unwrapErrPanic, [.err v] => .ok v s
  | .unwrapErrPanic, [.ok _] => .abort .unwrapPanic s
  | .get f, [.tuple fs] =>
    match lookup fs f with
    | some v => .ok v s
    | none => .stuck (.illTyped "no such field")
  -- `get` on an optional tuple
  | .get _, [.none] => .ok .none s
  | .get f, [.some (.tuple fs)] =>
    match lookup fs f with
    | some v => .ok (.some v) s
    | none => .stuck (.illTyped "no such field")
  | .merge, [.tuple a, .tuple b] => .ok (.tuple (mergeFields a b)) s
  | .mkList, vs => .ok (.list vs) s
  | .len, [.list vs] => .ok (.uint vs.length) s
  | .len, [.buff bs] => .ok (.uint bs.length) s
  | .len, [.ascii t] | .len, [.utf8 t] => .ok (.uint t.length) s
  -- big-endian; the type checker allows at most 16 bytes
  | .buffToUint, [.buff bs] => if bs.length ≤ 16 then .ok (.uint (bs.foldl (256 * · + ·) 0)) s else .stuck (.illTyped "buff-to-uint-be")
  | .varGet n, [] =>
    match s.var ctx.self n with
    | some v => .ok v s
    | none => .stuck (.illTyped "no such data variable")
  -- the VM checks what it is given against the declared type, before anything else
  | .varSet n t, [v] => if t.holds v = true then .ok (.bool true) (s.setVar ctx.self n v) else .abort .check s
  | .mapGet n t, [k] =>
    if t.holds k = true then
      match s.map ctx.self n k with
      | some v => .ok (.some v) s
      | none => .ok .none s
    else .abort .check s
  | .mapSet n t u, [k, v] =>
    if t.holds k = true ∧ u.holds v = true then .ok (.bool true) (s.setMap ctx.self n k (some v)) else .abort .check s
  | .mapInsert n t u, [k, v] =>
    if t.holds k = true ∧ u.holds v = true then
      match s.map ctx.self n k with
      | some _ => .ok (.bool false) s
      | none => .ok (.bool true) (s.setMap ctx.self n k (some v))
    else .abort .check s
  | .mapDelete n t, [k] =>
    if t.holds k = true then
      match s.map ctx.self n k with
      | some _ => .ok (.bool true) (s.setMap ctx.self n k none)
      | none => .ok (.bool false) s
    else .abort .check s
  | .ftBalance t, [.principal p] => .ok (.uint (s.ft ctx.self t p)) s
  | .ftSupply t, [] => .ok (.uint (s.supply ctx.self t)) s
  | .ftTransfer t, [.uint a, .principal src, .principal dst] =>
    if a = 0 then .ok (.err (.uint 3)) s
    else if src = dst then .ok (.err (.uint 2)) s
    else if s.ft ctx.self t src < a then .ok (.err (.uint 1)) s
    else if s.ft ctx.self t dst + a ≤ maxUint then
      if tooMuchMoved s src ctx.self t a = true then .abort .overflow s else
      .ok (.ok (.bool true))
        (((s.setFt ctx.self t src (s.ft ctx.self t src - a)).setFt ctx.self t dst
          (s.ft ctx.self t dst + a)).move src ctx.self t a)
    else .abort .overflow s
  | .ftMint t cap, [.uint a, .principal dst] =>
    if a = 0 then .ok (.err (.uint 1)) s
    else if s.supply ctx.self t + a ≤ maxUint then
      if overCap cap (s.supply ctx.self t + a) = true then .abort .supply s else
      .ok (.ok (.bool true))
        ((s.setSupply ctx.self t (s.supply ctx.self t + a)).setFt ctx.self t dst
          (s.ft ctx.self t dst + a))
    else .abort .overflow s
  | .ftBurn t, [.uint a, .principal src] =>
    if a = 0 then .ok (.err (.uint 1)) s
    else if s.ft ctx.self t src < a then .ok (.err (.uint 1)) s
    else if a ≤ s.supply ctx.self t then
      if tooMuchMoved s src ctx.self t a = true then .abort .overflow s else
      .ok (.ok (.bool true))
        (((s.setSupply ctx.self t (s.supply ctx.self t - a)).setFt ctx.self t src
          (s.ft ctx.self t src - a)).move src ctx.self t a)
    else .abort .underflow s
  | .nftOwner t u, [i] =>
    if u.holds i = true then
      match s.nft ctx.self t i with
      | some p => .ok (.some (.principal p)) s
      | none => .ok .none s
    else .abort .check s
  | .nftMint t u, [i, .principal dst] =>
    if u.holds i = true then
      match s.nft ctx.self t i with
      | some _ => .ok (.err (.uint 1)) s
      | none => .ok (.ok (.bool true)) (s.setNft ctx.self t i (some dst))
    else .abort .check s
  | .nftTransfer t u, [i, .principal src, .principal dst] =>
    if u.holds i = true then
      if src = dst then .ok (.err (.uint 2)) s else
      match s.nft ctx.self t i with
      | some p =>
        if p = src then .ok (.ok (.bool true)) ((s.setNft ctx.self t i (some dst)).moveNft src ctx.self t i)
        else .ok (.err (.uint 1)) s
      | none => .ok (.err (.uint 3)) s
    else .abort .check s
  | .nftBurn t u, [i, .principal src] =>
    if u.holds i = true then
      match s.nft ctx.self t i with
      | some p =>
        if p = src then .ok (.ok (.bool true)) ((s.setNft ctx.self t i none).moveNft src ctx.self t i)
        else .ok (.err (.uint 1)) s
      | none => .ok (.err (.uint 3)) s
    else .abort .check s
  | .stxBalance, [.principal p] => .ok (.uint (s.stx p)) s
  -- the memo, if there is one, only goes into an event
  | .stxTransfer, .uint a :: .principal src :: .principal dst :: _ =>
    if a = 0 then .ok (.err (.uint 3)) s
    else if src = dst then .ok (.err (.uint 2)) s
    else if src ≠ ctx.sender then .ok (.err (.uint 4)) s
    else if s.stx src < a then .ok (.err (.uint 1)) s
    else if s.stx dst + a ≤ maxUint then
      .ok (.ok (.bool true)) (((s.setStx src (s.stx src - a)).setStx dst (s.stx dst + a)).moveStx src a)
    else .abort .overflow s
  | .stxBurn, [.uint a, .principal src] =>
    if a = 0 then .ok (.err (.uint 3)) s
    else if src ≠ ctx.sender then .ok (.err (.uint 4)) s
    else if s.stx src < a then .ok (.err (.uint 1)) s
    else .ok (.ok (.bool true)) (((s.setStx src (s.stx src - a)).setStxSupply (s.stxSupply - a)).moveStx src a)
  | .txSender, [] => .ok (.principal ctx.sender) s
  | .contractCaller, [] => .ok (.principal ctx.caller) s
  | .currentContract, [] => .ok (.principal ctx.self) s
  | .blockTime, [] => .ok (.uint s.time) s
  | .stacksHeight, [] => .ok (.uint s.height) s
  | .burnHeight, [] => .ok (.uint s.burnHeight) s
  | .tenureHeight, [] => .ok (.uint s.tenureHeight) s
  | .print, [v] => .ok v (s.log v)
  | .blockInfo i t, [.uint h] => .ok (aboutBlock s i t h) s
  | .burnHeader, [.uint h] => .ok (if 2 ^ 32 ≤ h then .none else match s.chain.burnHeader h with | some b => .some (.buff b) | none => .none) s
  | .burnPox, [.uint h] => .ok (if 2 ^ 32 ≤ h then .none else match s.chain.pox h with
    | some (as, a) => .some (.tuple [("addrs", .list (as.map fun (h, v) => .tuple [("hashbytes", .buff h), ("version", .buff v)])), ("payout", .uint a)])
    | none => .none) s
  | .contractHash, [.principal (.standard _)] => .ok (.err (.uint 1)) s
  | .contractHash, [.principal (.contract c n)] => .ok (match s.chain.contractHash (.contract c n) with | some h => .ok (.buff h) | none => .err (.uint 2)) s
  | .stxAccount, [.principal p] =>
    .ok (.tuple [("locked", .uint (s.chain.locked p)), ("unlock-height", .uint (s.chain.unlockHeight p)), ("unlocked", .uint (s.stx p))]) s
  | .stxSupply, [] => .ok (.uint s.stxSupply) s
  | .sponsor, [] => .ok (match s.chain.sponsor with | some p => .some (.principal p) | none => .none) s
  | _, _ => .stuck (.illTyped "built-in arguments")

/-! ## Allowances -/

inductive Allowance where
  | ft (c : Principal) (token : String) (amount : Nat)
  | nft (c : Principal) (token : String) (ids : List Value)
  | stx (amount : Nat)
  /-- One for stacking, which nothing here can exceed. It still counts when the others are numbered. -/
  | other
  | all

def mkAllowances : List Allow → List Value → Option (List Allowance)
  | [], [] => some []
  | .ft t :: as, .principal (.contract c n) :: .uint a :: vs => (mkAllowances as vs).map (.ft (.contract c n) t a :: ·)
  | .nft t :: as, .principal (.contract c n) :: .list ids :: vs => (mkAllowances as vs).map (.nft (.contract c n) t ids :: ·)
  | .ftNamed :: as, .principal (.contract c n) :: .ascii t :: .uint a :: vs => (mkAllowances as vs).map (.ft (.contract c n) t a :: ·)
  | .nftNamed :: as, .principal (.contract c n) :: .ascii t :: .list ids :: vs => (mkAllowances as vs).map (.nft (.contract c n) t ids :: ·)
  | .stx :: as, .uint a :: vs => (mkAllowances as vs).map (.stx a :: ·)
  | .stacking :: as, .uint _ :: vs => (mkAllowances as vs).map (.other :: ·)
  | .pox :: as, vs => (mkAllowances as vs).map (.other :: ·)
  | .all :: as, vs => (mkAllowances as vs).map (.all :: ·)
  | _, _ => none

def covers (c : Principal) (t : String) : Allowance → Bool
  | .ft c' t' _ => decide (c = c') && (decide (t = t') || decide (t' = "*"))
  | _ => false

/-- The first allowance for this token that `total` exceeds, or 128 if there is none for it. -/
def violation (c : Principal) (t : String) (total : Nat) (found : Bool) (i : Nat) :
    List Allowance → Option Nat
  | [] => if found then none else some 128
  | a :: rest =>
    if covers c t a = true then
      match a with
      | .ft _ _ limit => if limit < total then some i else violation c t total true (i + 1) rest
      | _ => violation c t total found (i + 1) rest
    else violation c t total found (i + 1) rest

def minOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def hasAll : List Allowance → Bool
  | [] => false
  | .all :: _ => true
  | _ :: rest => hasAll rest

/-- The first allowance for some of the owner's fungible tokens that is exceeded. -/
def firstViolation (owner : Principal) (as : List Allowance)
    (m : List (Principal × Principal × String × Nat)) :
    List (Principal × Principal × String × Nat) → Option Nat
  | [] => none
  | (o, c, t, _) :: rest =>
    if o = owner then minOpt (violation c t (movedTotal owner c t m) false 0 as) (firstViolation owner as m rest)
    else firstViolation owner as m rest

/-- The identifiers allowed for token `t` by name, with the index of the first allowance for it. All of them count together. -/
def nftAllowed (c : Principal) (t : String) (i : Nat) : List Allowance → Option (Nat × List Value)
  | [] => none
  | .nft c' t' ids :: rest =>
    if c' = c ∧ t' = t then some (i, ids ++ match nftAllowed c t (i + 1) rest with | some (_, more) => more | none => [])
    else nftAllowed c t (i + 1) rest
  | _ :: rest => nftAllowed c t (i + 1) rest

def nftOutside (v : Value) : Option (Nat × List Value) → Option Nat
  | some (i, ids) => if v ∈ ids then none else some i
  | none => none

/-- An identifier must be allowed by name and by `"*"`, where there are allowances of both kinds. -/
def nftViolation (owner : Principal) (as : List Allowance) : List (Principal × Principal × String × Value) → Option Nat
  | [] => none
  | (o, c, t, v) :: rest =>
    if o = owner then
      minOpt (match nftAllowed c t 0 as, nftAllowed c "*" 0 as with
        | none, none => some 128
        | a, b => minOpt (nftOutside v a) (nftOutside v b)) (nftViolation owner as rest)
    else nftViolation owner as rest

/-- STX that `owner` sent and burned, together. -/
def stxTotal (owner : Principal) : List (Principal × Nat) → Nat
  | [] => 0
  | (o, a) :: rest => if o = owner then a + stxTotal owner rest else stxTotal owner rest

/-- The first STX allowance that `total` exceeds, or 128 if there is none at all. -/
def stxExceeded (total : Nat) (found : Bool) (i : Nat) : List Allowance → Option Nat
  | [] => if found then none else some 128
  | .stx limit :: rest => if limit < total then some i else stxExceeded total true (i + 1) rest
  | _ :: rest => stxExceeded total found (i + 1) rest

def stxViolation (owner : Principal) (as : List Allowance) (m : List (Principal × Nat)) : Option Nat :=
  if stxTotal owner m = 0 then none else stxExceeded (stxTotal owner m) false 0 as

/-- The first allowance that `owner` exceeded by the time of `s`, or 128 for something that has none. -/
def exceeded (owner : Principal) (as : List Allowance) (s : State) : Option Nat :=
  minOpt (stxViolation owner as s.stxMoved) (minOpt (nftViolation owner as s.nftMoved) (firstViolation owner as s.moved s.moved))

/-- What `as-contract?` and `restrict-assets?` do once their body has finished in state `s'`; `s` is the state before it.
An early return or abort inside the body still goes through the allowance check. -/
def closeAsContract (owner : Principal) (as : List Allowance) (s : State) (r : Out Value) : Out Value :=
  let check (s' : State) (k : State → Out Value) : Out Value :=
    if hasAll as = true then k (s'.addMoved s) else
    match exceeded owner as s' with
    | some i => .ok (.err (.uint i)) s
    | none => k (s'.addMoved s)
  match r with
  | .ok v s' => check s' fun s'' => .ok (.ok v) s''
  | .ret v s' => check s' fun s'' => .ret v s''
  | .abort e s' => check s' fun s'' => .abort e s''
  | .stuck w => .stuck w

/-! ## Expressions and calls -/

/-- The arguments of each call that `map` makes: one item of every sequence, for as long as the shortest lasts. -/
def rows : List Value → Option (List (List Value))
  | [] => none
  | [v] => v.items.map fun vs => vs.map ([·])
  | v :: rest => match v.items, rows rest with
    | some vs, some rs => some (List.zipWith (· :: ·) vs rs)
    | _, _ => none

/-- Runs a call. `inter` is true for `contract-call?`, false for a call within the contract. -/
abbrev Caller := (inter : Bool) → Ctx → Principal → String → List Value → State → Out Value

/-- What an expression needs from the world: to run a call, and whether a contract's function fits a trait. -/
structure Handler where
  call : Caller
  fit : TraitId → Principal → String → Fit

/-- What the VM does with the result of a call through a trait: it must be of the type that the trait says. -/
def Fit.close (r : Out Value) (s : State) : Fit → Out Value
  | .declared => r
  | .fits t => r.bind fun v s => if t.holds v = true then .ok v s else .abort .check s
  | .differs => .abort .check s
  | .unknown => .stuck (.illTyped "a call through a trait needs the contract called, and unless that has `impl-trait`, the one that defines the trait")

mutual
def eval (h : Handler) (ctx : Ctx) (env : List (String × Value)) : Expr → State → Out Value
  | .lit v, s => .ok v s
  | .var n, s =>
    match lookup env n with
    | some v => .ok v s
    | none => .stuck (.illTyped "unbound name")
  | .let1 n e b, s => (eval h ctx env e s).bind fun v s => eval h ctx ((n, v) :: env) b s
  | .seq e b, s => (eval h ctx env e s).bind fun _ s => eval h ctx env b s
  | .ite c t e, s => (eval h ctx env c s).bind fun v s =>
    match v with
    | .bool b => if b = true then eval h ctx env t s else eval h ctx env e s
    | _ => .stuck (.illTyped "condition")
  | .ret e, s => (eval h ctx env e s).bind fun v s => .ret v s
  | .op o args, s => (evalArgs h ctx env args s).bind fun vs s => evalOp ctx o vs s
  | .tuple ns es, s => (evalArgs h ctx env es s).bind fun vs s => .ok (.tuple (mkFields ns vs)) s
  | .tryE e, s => (eval h ctx env e s).bind fun v s =>
    match v with
    | .ok v => .ok v s
    | .some v => .ok v s
    | .err v => .ret (.err v) s
    | .none => .ret .none s
    | _ => .stuck (.illTyped "try!")
  | .unwrapE e o, s => (eval h ctx env e s).bind fun v s => (eval h ctx env o s).bind fun t s =>
    match v with
    | .ok v => .ok v s
    | .some v => .ok v s
    | .err _ => .ret t s
    | .none => .ret t s
    | _ => .stuck (.illTyped "unwrap!")
  | .unwrapErrE e o, s => (eval h ctx env e s).bind fun v s => (eval h ctx env o s).bind fun t s =>
    match v with
    | .err v => .ok v s
    | .ok _ => .ret t s
    | _ => .stuck (.illTyped "unwrap-err!")
  | .matchOpt e n a b, s => (eval h ctx env e s).bind fun v s =>
    match v with
    | .some v => eval h ctx ((n, v) :: env) a s
    | .none => eval h ctx env b s
    | _ => .stuck (.illTyped "match")
  | .matchRes e n a m b, s => (eval h ctx env e s).bind fun v s =>
    match v with
    | .ok v => eval h ctx ((n, v) :: env) a s
    | .err v => eval h ctx ((m, v) :: env) b s
    | _ => .stuck (.illTyped "match")
  | .call f args, s => (evalArgs h ctx env args s).bind fun vs s => h.call false ctx ctx.self f vs s
  | .callContract p f args, s => (evalArgs h ctx env args s).bind fun vs s => h.call true ctx p f vs s
  | .callTrait x t f args, s =>
    match lookup env x with
    -- a contract can't be passed to itself as a trait and called
    | some (.principal p) => (evalArgs h ctx env args s).bind fun vs s =>
        if p = ctx.self then .abort .check s else (h.fit t p f).close (h.call true ctx p f vs s) s
    | _ => .stuck (.illTyped "trait")
  | .asContract ks es body, s => (evalArgs h ctx env es s).bind fun vs s =>
    match mkAllowances ks vs with
    | some as => closeAsContract ctx.self as s
        (eval h { ctx with sender := ctx.self, caller := ctx.self } env body s.clearMoved)
    | none => .stuck (.illTyped "allowance")
  | .restrict o ks es body, s => (eval h ctx env o s).bind fun o s => (evalArgs h ctx env es s).bind fun vs s =>
    match o, mkAllowances ks vs with
    | .principal o, some as => closeAsContract o as s (eval h ctx env body s.clearMoved)
    | _, _ => .stuck (.illTyped "allowance")
  | .asSelf body, s => eval h { ctx with sender := ctx.self, caller := ctx.self } env body s
  | .fold f l i, s => (eval h ctx env l s).bind fun l s => (eval h ctx env i s).bind fun i s =>
    match l.items with
    | some vs => foldVals h.call ctx f vs i s
    | none => .stuck (.illTyped "fold")
  | .map f ls, s => (evalArgs h ctx env ls s).bind fun ls s =>
    match rows ls with
    | some rs => (mapVals h.call ctx f rs s).bind fun vs s => .ok (.list vs) s
    | none => .stuck (.illTyped "map")
  | .filter f l, s => (eval h ctx env l s).bind fun l s =>
    match l.items with
    | some vs => (filterVals h.call ctx f vs s).bind fun vs s => .ok (l.ofItems vs) s
    | none => .stuck (.illTyped "filter")
def evalArgs (h : Handler) (ctx : Ctx) (env : List (String × Value)) : List Expr → State → Out (List Value)
  | [], s => .ok [] s
  | e :: es, s => (eval h ctx env e s).bind fun v s =>
    (evalArgs h ctx env es s).bind fun vs s => .ok (v :: vs) s
def foldVals (h : Caller) (ctx : Ctx) (f : String) : List Value → Value → State → Out Value
  | [], acc, s => .ok acc s
  | v :: vs, acc, s => (h false ctx ctx.self f [v, acc] s).bind fun acc s => foldVals h ctx f vs acc s
def mapVals (h : Caller) (ctx : Ctx) (f : String) : List (List Value) → State → Out (List Value)
  | [], s => .ok [] s
  | args :: rest, s => (h false ctx ctx.self f args s).bind fun v s =>
    (mapVals h ctx f rest s).bind fun vs s => .ok (v :: vs) s
def filterVals (h : Caller) (ctx : Ctx) (f : String) : List Value → State → Out (List Value)
  | [], s => .ok [] s
  | v :: vs, s => (h false ctx ctx.self f [v] s).bind fun keep s =>
    match keep with
    | .bool b => (filterVals h ctx f vs s).bind fun vs s => .ok (if b = true then v :: vs else vs) s
    | _ => .stuck (.illTyped "filter")
end

/-- How a function's result and state are settled. `s` is the state before the call. A private
function has no transaction frame, a public one keeps its changes only on `ok`, and a read-only one
never keeps any. -/
def finish (k : FnKind) (s : State) (v : Value) (s' : State) : Out Value :=
  match k with
  | .priv => .ok v s'
  | .readOnly => .ok v s
  | .pub =>
    match v with
    | .ok _ => .ok v s'
    | .err _ => .ok v s
    | _ => .stuck (.illTyped "public function result")

def closeCall (k : FnKind) (s : State) (r : Out Value) : Out Value :=
  match r with
  | .ok v s' => finish k s v s'
  | .ret v s' => finish k s v s'
  | .abort e s' => .abort e (if k = .priv then s' else s)
  | .stuck w => .stuck w

def bindParams : List String → List Value → Option (List (String × Value))
  | [], [] => some []
  | n :: ns, v :: vs => (bindParams ns vs).map ((n, v) :: ·)
  | _, _ => none

/-- Do the arguments have the declared types? -/
def takes : List Shape → List Value → Bool
  | t :: ts, v :: vs => t.holds v && takes ts vs
  | _, _ => true

def callee (inter : Bool) (ctx : Ctx) (p : Principal) : Ctx :=
  if inter = true then { sender := ctx.sender, caller := ctx.self, self := p } else ctx

def callN (w : World) : Nat → Caller
  | 0 => fun _ _ _ _ _ _ => .stuck .depth
  | d + 1 => fun inter ctx p f args s =>
    match w.find p f with
    | none => .stuck (.illTyped "no such function")
    | some fd =>
      if inter = true ∧ fd.kind = .priv then .stuck (.illTyped "private function") else
      match bindParams fd.params args with
      | none => .stuck (.illTyped "argument count")
      | some env =>
        if takes fd.types args = true then closeCall fd.kind s (eval ⟨callN w d, w.fit⟩ (callee inter ctx p) env fd.body s)
        else .abort .check s

/-- A transaction: `sender` calls a public function directly. It aborts if an argument doesn't have
its declared type, as every call does, so a theorem that one succeeds has to say what its arguments are. Whether a contract given as a
trait fits it is checked only when it is called. -/
def transact (w : World) (depth : Nat) (sender p : Principal) (f : String) (args : List Value)
    (s : State) : Out Value :=
  match w.find p f with
  | some ⟨.pub, _, _, _⟩ => callN w depth true ⟨sender, sender, sender⟩ p f args s
  | _ => .stuck (.illTyped "not a public function")

/-- A call to a public function from outside the modelled contracts: from a user (`caller = sender`),
or from any other contract, such as a multisig, in a transaction that `sender` signed. -/
def contractCall (w : World) (depth : Nat) (sender caller p : Principal) (f : String) (args : List Value)
    (s : State) : Out Value :=
  callN w depth true ⟨sender, caller, caller⟩ p f args s

/-- Set a contract's data variables to their initial values and run its top-level expressions, in the VM's order. The account in
the contract's name deploys it. The VM does this once, before the contract has any storage; that `s` has none is for the
theorem to say. A deployment that fails changes nothing. -/
def deploy (w : World) (depth : Nat) (c : Contract) (s : State) : Out Unit :=
  match go c.init s with
  | .abort e _ => .abort e s
  | .ret v _ => .ret v s
  | r => r
where
  sender : Principal := .standard (principalCode c.id)
  go : List (Option String × Expr) → State → Out Unit
    | [], s => .ok () s
    | (n, e) :: rest, s =>
      (eval ⟨callN w depth, w.fit⟩ ⟨sender, sender, c.id⟩ [] e s).bind fun v s =>
        match n with
        | none => go rest s
        -- a constant that is set at deployment has no declared type
        | some n => if (lookup c.decls.vars n).all (·.holds v) = true then go rest (s.setVar c.id n v) else .abort .check s

/-- What a transaction leaves behind: its changes on `ok`, otherwise nothing. -/
def Out.result (s : State) : Out Value → Option Value × State
  | .ok v s' => (some v, s')
  | _ => (none, s)

-- Proofs open calls one at a time, by a rule. Otherwise comparing two different calls would run both.
attribute [irreducible] callN

end Clarity
