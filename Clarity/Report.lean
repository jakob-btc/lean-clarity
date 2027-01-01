import Clarity.Guards

/-!
# What a function does with money, settings and its caller

`report w p f` answers three questions about a public function, without a proof from the user:

* Who does it work for? `Findings.guards` are found by reading the source, and `onlyFor` confirms them, so `contractCall_only` applies.
  Without one, `Findings.asks` says what the function compares the caller with.
* Whose tokens and STX can it move? `Findings.pays`.
* Which variables and maps can it set outright, to something that the caller chose or that is written in the source? `Findings.sets`.
* Which variables can it only shift, by something that the caller chose? `Findings.shifts`.

All but the first come from following each value back to where it came from: the caller, an argument, or storage. No theorem relies on them.
What a function can change at all is a question for `changesOnly`, which has one.
-/
namespace Clarity.Report
open Clarity

/-- Where a value comes from. -/
inductive Origin where
  /-- `tx-sender` or `contract-caller`, as the function was called. -/
  | caller
  /-- An argument of the public function. -/
  | arg (name : String)
  | cell (c : Cell)
  /-- One of several constants. -/
  | fixed
  /-- The result of a function that isn't here, or something about the chain. -/
  | other
deriving DecidableEq, Repr

/-- What is known of a value. Options and responses count as what they hold, and a list as its items. -/
structure Abs where
  /-- The value itself, if it is a constant, or the address of a contract that acts as itself. -/
  val : Option Value := none
  /-- It is the caller's address. -/
  who : Bool := false
  from_ : List Origin := []
  /-- It is this field of a tuple in storage. -/
  field : Option String := none
  /-- The fields of a tuple, where they are known. -/
  fields : List (String × Abs) := []
  /-- Where the other fields come from, after `merge`. -/
  rest : List Origin := []
deriving BEq, Inhabited

/-- A value made from others. -/
def Abs.of (as : List Abs) (more : List Origin := []) : Abs := { from_ := (more ++ as.flatMap fun a => a.from_ ++ a.rest).eraseDups }
/-- One value or the other. -/
partial def Abs.join (a b : Abs) : Abs :=
  let same := a.val == b.val
  { val := if same then a.val else none, who := a.who && b.who
    from_ := (a.from_ ++ b.from_ ++ if !same && (a.val.isSome || b.val.isSome) then [Origin.fixed] else []).eraseDups
    field := if a.field == b.field then a.field else none
    fields := if a.fields.map (·.1) = b.fields.map (·.1) then a.fields.zipWith (fun x y => (x.1, x.2.join y.2)) b.fields else []
    rest := (a.rest ++ b.rest).eraseDups }
def Abs.get (a : Abs) (f : String) : Abs :=
  match a.fields.lookup f, a.val, a.from_, a.field with
  | some b, _, _, _ => b
  | _, some (.tuple fs), _, _ => { val := lookup fs f }
  | _, none, [.cell (.var ..)], none => { a with field := some f }
  | _, _, _, _ => .of [a]
def Abs.address (p : Principal) : Abs := { val := some (.principal p) }
/-- The caller's address, or something that depends on the caller alone. -/
def Abs.isCaller (a : Abs) : Bool := a.val.isNone && (a.who || a.from_ = [.caller])

/-- Whose tokens move. -/
inductive Payer where
  /-- A fixed address: the contract that the report is about, one that it calls, or any other. -/
  | contract (p : Principal)
  /-- An address that comes from here. If it is an argument, the caller may be able to name the contract. -/
  | from_ (l : List Origin)
deriving DecidableEq, Repr

/-- What moves. -/
inductive Asset where
  | stx
  | ft (contract : Principal) (token : String)
  | nft (contract : Principal) (token : String)
  /-- What a contract that isn't here calls its `transfer`. `none` if the caller chooses the contract. -/
  | unseen (contract : Option Principal)
  /-- Anything the contract has: it calls a function that isn't here, as itself. -/
  | any (contract : Option Principal) (fn : String)
deriving DecidableEq, Repr

structure Facts where
  pays : List (Payer × Asset) := []
  mints : List Cell := []
  acts : List (Principal × Option Principal × String) := []
  sets : List Cell := []
  shifts : List Cell := []
  /-- Something moves, whoever pays. -/
  moves : Bool := false
  /-- Maps in which it makes an entry about the caller, and those in which it makes one for an argument. -/
  joins : List Cell := []
  admits : List Cell := []
  /-- What the caller is compared with, or looked up in. -/
  asks : List Origin := []
  keys : List Key := []
  checks : List Fn := []
  seen : List ((Principal × String × List Abs × Abs × Abs × Bool) × Abs) := []

abbrev M := StateM Facts

def add {α : Type} [DecidableEq α] (l : List α) (a : α) : List α := if a ∈ l then l else l ++ [a]

structure Here where
  /-- The contract that the report is about, and the one whose code runs. -/
  root : Principal
  self : Principal
  sender : Abs
  caller : Abs
  /-- Inside `as-contract?` without allowances, nothing of the contract's can move. -/
  frozen : Bool := false
  env : List (String × Abs) := []

/-- The contract that is `tx-sender` here, if one acts as itself. -/
def Here.acting (h : Here) : Option Principal := match h.sender.val with
  | some (.principal p) => some p
  | _ => none

def pay (h : Here) (payer : Abs) (a : Asset) : M Unit := do
  modify fun s => { s with moves := true }
  let p? : Option Payer := match payer.val with
    | some (.principal p) => if h.frozen then none else some (.contract p)
    | some _ => none
    | none => if payer.isCaller then none else some (.from_ payer.from_)
  if let some p := p? then modify fun s => { s with pays := add s.pays (p, a) }

/-- The caller is compared with `b`, or looked up in it, which `inside` turns into a key. -/
def ask (b : Abs) (inside : Cell → Option Key := fun _ => none) : M Unit := do
  for x in b.from_ do
    if x ≠ .caller && x ≠ .other then modify fun s => { s with asks := add s.asks x }
  if b.val.isSome then modify fun s => { s with asks := add s.asks .fixed }
  let key? : Option Key := match b.val, b.from_ with
    | some (.principal p), _ => some (.address p)
    | none, [.cell c] => match inside c, c with
      | some k, _ => some k
      | none, .var p n => match b.field with
        | some f => some (.field p n f)
        | none => some (.var p n)
      | _, _ => none
    | _, _ => none
  if let some k := key? then modify fun s => { s with keys := add s.keys k }

/-- A write to a variable or a map: does the caller or the source decide what is written, rather than what was stored before? -/
def write (c : Cell) (parts : List Abs) : M Unit := do
  let ok := parts.all fun a => a.from_.all fun
    | .arg _ | .fixed => true
    -- but a map's entry about the caller is the caller's own
    | .caller => match c with | .var .. => true | _ => false
    | _ => false
  if ok then modify fun s => { s with sets := add s.sets c }

/-- The value written to a variable depends on an argument, and also on what was stored or on the chain: `(+ (var-get fee) by)`. Maps are
left out, since most functions that update an entry do this. -/
def shift (c : Cell) (value : Abs) : M Unit := do
  let l := value.from_ ++ value.rest
  if l.any (· matches .arg _) && l.any (fun | .cell _ | .other => true | _ => false) then
    modify fun s => { s with shifts := add s.shifts c }

def runOp (h : Here) (o : Op) (as : List Abs) : M Abs := do
  let p := h.self
  match o, as with
  | .txSender, _ => return h.sender
  | .contractCaller, _ => return h.caller
  | .currentContract, _ => return .address p
  | .isEq, [a, b] =>
    if a.isCaller && !b.isCaller then ask b
    if b.isCaller && !a.isCaller then ask a
    if let (some x, some y) := (a.val, b.val) then return { val := some (.bool (decide (x = y))) }
    return .of as
  | .pure .indexOf, [l, x] => if x.isCaller then ask { l with val := none } fun
                                | .var p n => some (.listed p n)
                                | _ => none
                              return .of as
  | .mkSome, [a] | .mkOk, [a] | .mkErr, [a] | .unwrapPanic, [a] | .unwrapErrPanic, [a] => return a
  | .defaultTo, [a, b] => return a.join b
  -- what matters of an update is what it puts in
  | .merge, [a, b] => return { from_ := b.from_, rest := (a.from_ ++ a.rest).eraseDups
                               fields := b.fields ++ a.fields.filter fun f => (b.fields.lookup f.1).isNone }
  | .mkList, a :: as => return as.foldl .join a
  | .get f, [a] =>
    for c in a.from_ do
      if let .cell (.map p n) := c then
        modify fun s => if .entry p n ∈ s.keys then { s with keys := add s.keys (.entryField p n f) } else s
    return a.get f
  | .varGet n, _ => return .of [] [.cell (.var p n)]
  | .mapGet n _, [k] =>
    if k.from_.contains .caller then
      ask (.of [] [.cell (.map p n)]) fun _ => some (.entry p n)
      -- `findGuard` keeps the last of those that will do
      modify fun s => { s with keys := add s.keys (.flag p n) }
    return .of [] [.cell (.map p n)]
  | .varSet n _, [v] => write (.var p n) [v]; shift (.var p n) v; return {}
  | .mapSet n .., [k, v] | .mapInsert n .., [k, v] =>
    if k.from_.contains .caller then modify fun s => { s with joins := add s.joins (.map p n) }
    else if !k.from_.isEmpty && k.from_.all (fun | .arg _ => true | _ => false) then modify fun s => { s with admits := add s.admits (.map p n) }
    write (.map p n) [k, v]; return {}
  | .mapDelete n _, [k] => write (.map p n) [k]; return {}
  | .ftTransfer t, _ :: a :: _ | .ftBurn t, _ :: a :: _ => pay h a (.ft p t); return {}
  | .nftTransfer t _, _ :: a :: _ | .nftBurn t _, _ :: a :: _ => pay h a (.nft p t); return {}
  | .ftMint t _, _ => modify fun s => { s with mints := add s.mints (.supply p t) }; return {}
  | .nftMint t _, _ => modify fun s => { s with mints := add s.mints (.nft p t) }; return {}
  -- only `tx-sender` can pay in STX
  | .stxTransfer, _ | .stxBurn, _ => pay h h.sender .stx; return {}
  | .ftBalance t, _ => return .of as [.cell (.ft p t)]
  | .ftSupply t, _ => return .of as [.cell (.supply p t)]
  | .nftOwner t _, [a] =>
    return .of [a] [.cell (.nft p t)]
  | .stxBalance, _ | .stxAccount, _ => return .of as [.cell .stx]
  | .blockTime, _ | .stacksHeight, _ | .burnHeight, _ | .tenureHeight, _ | .blockInfo .., _ | .burnHeader, _ | .burnPox, _
  | .contractHash, _ | .stxSupply, _ | .sponsor, _ => return .of as [.other]
  | _, _ => return .of as

/-- A call to a function that isn't here. By its name, `transfer` moves tokens of its second argument, as the standards for tokens say.
Whatever else it is, it can use what belongs to a contract that calls it as itself. -/
def unseen (h : Here) (p : Option Principal) (f : String) (as : List Abs) : M Abs := do
  match f, as with
  | "transfer", _ :: a :: _ :: _ | "transfer-memo", _ :: a :: _ :: _ => pay h a (.unseen p)
  | _, _ => pure ()
  if let some q := h.acting then
    if h.frozen then modify fun s => { s with acts := add s.acts (q, p, f) }
    else if f ∉ ["transfer", "transfer-memo"] then modify fun s => { s with pays := add s.pays (.contract q, .any p f) }
  return .of as [.other]

mutual
partial def run (w : World) (h : Here) (e : Expr) : M Abs := do
  let go := run w h
  let with_ (n : String) (a : Abs) := run w { h with env := (n, a) :: h.env }
  match e with
  | .lit v => return { val := some v }
  | .var n => return (h.env.lookup n).getD {}
  | .let1 n a b => with_ n (← go a) b
  | .seq a b => let _ ← go a; go b
  | .ite c a b => match (← go c).val with
    | some (.bool true) => go a
    | some (.bool false) => go b
    | _ => return (← go a).join (← go b)
  | .ret a => go a
  -- `(asserts! (not (is-eq tx-sender recipient)) …)` doesn't say who may call
  | .op .not [.op .isEq es] => return .of (← es.mapM go)
  | .op o es => runOp h o (← es.mapM go)
  | .tuple ns es => let as ← es.mapM go; return { Abs.of as with fields := ns.zip as }
  | .tryE a => go a
  | .unwrapE a b | .unwrapErrE a b => let r ← go a; let _ ← go b; return r
  | .matchOpt a n b c => return (← with_ n (← go a) b).join (← go c)
  | .matchRes a n b m c => let r ← go a; return (← with_ n r b).join (← with_ m r c)
  | .call f es => callFn w h h.self f (← es.mapM go)
  | .callContract p f es => callFn w h p f (← es.mapM go)
  | .callTrait x _ f es =>
    let as ← es.mapM go
    match (h.env.lookup x).bind (·.val) with
    | some (.principal p) => callFn w h p f as
    | _ => do
      -- who names the contract decides what it answers
      let _ ← unseen h none f as
      let named := (h.env.lookup x).getD {}
      return .of (named :: as) (if named.from_.isEmpty then [.other] else [])
  | .asSelf b => run w (itself false) b
  | .asContract ks es b =>
    let _ ← es.mapM go
    run w (itself (ks.all fun k => k = .stacking || k = .pox)) b
  | .restrict o _ es b => let _ ← (o :: es).mapM go; go b
  | .fold f a b =>
    let a ← go a; let b ← go b
    return b.join (← callFn w h h.self f [a, .of [a, b]])
  | .filter f a => let a ← go a; let _ ← callFn w h h.self f [a]; return a
  | .map f es => callFn w h h.self f (← es.mapM go)
where
  itself (frozen : Bool) : Here := { h with sender := .address h.self, caller := .address h.self, frozen }

partial def callFn (w : World) (h : Here) (p : Principal) (f : String) (as : List Abs) : M Abs := do
  let some fd := w.find p f | unseen h (some p) f as
  let caller := if p = h.self then h.caller else .address h.self
  if as.head?.any (·.isCaller) then modify fun s => { s with checks := add s.checks (p, f) }
  let key := (p, f, as, h.sender, caller, h.frozen)
  if let some (_, r) := (← get).seen.find? (·.1 == key) then return r
  let r ← run w { h with self := p, caller, env := fd.params.zip as } fd.body
  modify fun s => { s with seen := (key, r) :: s.seen }
  return r
end

/-- The answers for one public function. -/
structure Findings where
  /-- Each says that the function only succeeds for some addresses. `onlyFor` confirms it, so it is a theorem. -/
  guards : List (Who × Guard) := []
  /-- They hold if every contract that it is given as a trait is one of the world: it calls one before the check. -/
  assumes : Bool := false
  /-- It never succeeds. -/
  never : Bool := false
  asks : List Origin := []
  pays : List (Payer × Asset) := []
  mints : List Cell := []
  /-- As which contract it calls functions that aren't here, without letting them move what that contract has. `none` if the caller names
  the one that it calls, which can then do what others allow this contract to do. -/
  acts : List (Principal × Option Principal × String) := []
  sets : List Cell := []
  /-- Variables that it changes by an amount that the caller chooses, from what was stored or what the chain says. -/
  shifts : List Cell := []
  /-- Some tokens or STX move, if only the caller's own. -/
  moves : Bool := false
  joins : List Cell := []
  admits : List Cell := []
  /-- Everything that it can change. -/
  changes : List Cell := []
  /-- `changesOnly` confirms that `changes` has everything. -/
  complete : Bool := false

/-- Leave out what isn't needed. -/
def shrink {α : Type} (ok : List α → Bool) : (kept : List α) → List α → List α
  | kept, [] => kept
  | kept, a :: l => if ok (kept ++ l) then shrink ok kept l else shrink ok (kept ++ [a]) l

/-- The smallest guard that `onlyFor` accepts, of the addresses and checks that were found. -/
def findGuard (w : World) (p : Principal) (f : String) (who : Who) (keys : List Key) (checks : List Fn) (closed : Bool) : Option Guard :=
  let ok (keys : List Key) (checks : List Fn) := onlyFor w p f who { keys, checks } closed
  if ok keys [] then some { keys := shrink (ok · []) [] keys }
  else if ok keys checks then
    let checks := shrink (ok keys) [] checks
    some { keys := shrink (ok · checks) [] keys, checks }
  else none

def report (w : World) (p : Principal) (f : String) : Findings :=
  match w.find p f with
  | none => {}
  | some fd =>
    let who : Abs := { who := true, from_ := [.caller] }
    let h : Here := { root := p, self := p, sender := who, caller := who, env := fd.params.map fun n => (n, .of [] [.arg n]) }
    let facts := ((run w h fd.body).run {}).2
    let changes := cellsWritten w p f
    let never := onlyFor w p f .caller {}
    -- a function that changes something isn't a check
    let checks := facts.checks.filter fun (q, g) => changesOnly w q g []
    let find (closed : Bool) : List (Who × Guard) :=
      let guard (who : Who) := ((findGuard w p f who facts.keys checks closed).map ((who, ·))).toList
      let one := guard .sender ++ guard .caller
      if one.isEmpty then guard .either else one
    let guards := if never then [] else find false
    let assumed := if never || !guards.isEmpty then [] else find true
    { guards := guards ++ assumed, assumes := !assumed.isEmpty, never, asks := facts.asks, pays := facts.pays, mints := facts.mints
      acts := facts.acts, sets := facts.sets, shifts := facts.shifts.filter (!facts.sets.contains ·), moves := facts.moves
      joins := facts.joins, admits := facts.admits, changes, complete := changesOnly w p f changes }

/-- Can the payer be an address that the function doesn't compare the caller with? -/
def Findings.risky (a : Findings) : Payer → Bool
  | .contract _ => true
  | .from_ l => l.isEmpty || l.any fun x => x ≠ .caller && !a.asks.contains x

/-- It pays from the contract, mints, decides a setting, or lets the caller's contract act as this one. Shifting something counts if nothing
moves. Otherwise it is a total that follows a payment, as a rule. -/
def Findings.matters (a : Findings) : Bool :=
  a.pays.any (a.risky ·.1) || !a.mints.isEmpty || !a.sets.isEmpty || a.acts.any (·.2.1.isNone) || (!a.shifts.isEmpty && !a.moves)

/-- Did it find a limit on who can call the function, other than an entry in one of the maps `opened`? -/
def Findings.limited (a : Findings) (opened : List Cell) : Bool :=
  a.never || a.guards.any fun (_, G) => G.keys.all fun
    | .entry p m | .flag p m | .entryField p m _ => !opened.contains (.map p m)
    | .on .. => false
    | _ => true

/-- Maps in which anyone can get an entry, by calling some of these functions: what a user deposited, say. An entry there is no permission.
A function that compares its caller with something doesn't count if it makes an entry for an argument. It adds an admin, as a rule. -/
partial def open_ (all : List Findings) (opened : List Cell := []) : List Cell :=
  let more := ((all.filter (!·.limited opened)).flatMap fun a => a.joins ++ if a.asks.isEmpty then a.admits else []).eraseDups
  if more.all opened.contains then opened else open_ all (opened ++ more).eraseDups

/-- A place to look: it `matters`, and nothing was found that limits who can call it. That isn't a bug in itself. -/
def Findings.look (a : Findings) (opened : List Cell) : Bool := a.matters && !a.limited opened

end Clarity.Report
