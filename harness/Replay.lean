import Clarity.Parse
import Coverage
import Clarity.Explore
import Show

/-!
# Replaying a recorded trace

Reads a trace recorded on the official VM, runs the same deployments and transactions in the Lean
interpreter, and compares every result, print event, data variable, token balance and STX balance after each step.
A trace of mode `ast` instead holds the official parser's result for each contract, compared with ours.

Replays also note every branch and built-in outcome they reach, to find what the traces between them missed.
-/
open Lean Clarity Coverage

def depth : Nat := 64

structure Run where
  world : World := []
  state : State
  steps : Nat := 0
  mismatches : List String := []
  /-- The same contracts, rewritten to note what they reach. -/
  noted : World := []
  /-- Everyone who takes part in the trace. -/
  people : List String := []
  sites : Array Site := #[]
  /-- What the VM has said about each block. -/
  blocks : Std.HashMap Nat (List (String × Value)) := {}

def err {α} (s : String) : IO α := throw (IO.userError s)

def ofExcept {α} : Except String α → IO α
  | .ok a => pure a
  | .error e => err e

def str (j : Json) (k : String) : IO String := ofExcept (j.getObjValAs? String k)
def nat (j : Json) (k : String) : IO Nat := do
  match (← str j k).toNat? with
  | some n => pure n
  | none => err s!"{k}: not a number"

def fields (j : Json) : IO (List (String × Json)) := do
  return (← ofExcept j.getObj?).toList

/-- `SP….contract.token` to the contract and the token. -/
def assetId (s : String) : IO (Principal × String) := do
  match s.splitOn "." with
  | [a, c, t] => return (← ofExcept (Parse.contractId s!"{a}.{c}"), t)
  | _ => err s!"bad asset {s}"

def short (s : String) : String := if s.length > 300 then (s.take 300).toString ++ "…" else s

/-- Differences between the recorded observation and the model's state. -/
def compareState (people : List String) (o : Json) (s : State) : IO (List String) := do
  let mut bad := []
  for (c, vs) in ← fields (← ofExcept (o.getObjVal? "vars")) do
    let p ← ofExcept (Parse.contractId c)
    for (n, v) in ← fields vs do
      let want ← ofExcept (Parse.value (← ofExcept v.getStr?))
      if s.var p n != some want then
        bad := s!"{c} {n}: VM {short (toString v)}, Lean {short (reprStr (s.var p n))}" :: bad
  for (a, bs) in ← fields (← ofExcept (o.getObjVal? "ft")) do
    let (p, t) ← assetId a
    let mut total := 0
    for (w, v) in ← fields bs do
      let who ← ofExcept (Parse.contractId w)
      let some want := (← ofExcept v.getStr?).toNat? | err "bad balance"
      if s.ft p t who != want then
        bad := s!"{a} balance of {w}: VM {want}, Lean {s.ft p t who}" :: bad
      total := total + want
    if s.supply p t != total then bad := s!"{a} supply: VM {total}, Lean {s.supply p t}" :: bad
    -- the VM lists everyone who has held the token, so nobody else may hold any in the model
    for w in people do
      unless (← fields bs).any (·.1 == w) do
        let who ← ofExcept (Parse.contractId w)
        if s.ft p t who != 0 then bad := s!"{a} balance of {w}: VM none, Lean {s.ft p t who}" :: bad
  -- STX balances, which the VM too lists for everyone who has held any
  let stx ← fields (← ofExcept (o.getObjVal? "stx"))
  for (w, v) in stx do
    let who ← ofExcept (Parse.contractId w)
    let some want := (← ofExcept v.getStr?).toNat? | err "bad balance"
    if s.stx who != want then bad := s!"STX of {w}: VM {want}, Lean {s.stx who}" :: bad
  for w in people do
    unless stx.any (·.1 == w) do
      let who ← ofExcept (Parse.contractId w)
      if s.stx who != 0 then bad := s!"STX of {w}: VM none, Lean {s.stx who}" :: bad
  for m in ← ofExcept (o.getObjValAs? (List (List String)) "nfts") do
    let [a, i, w] := m | err "bad token entry"
    let (p, t) ← assetId a
    let want ← if w == "none" then pure none else some <$> ofExcept (Parse.contractId w)
    let have_ := s.nft p t (← ofExcept (Parse.value i))
    if have_ != want then bad := s!"owner of {a} {i}: VM {w}, Lean {reprStr have_}" :: bad
  for m in ← ofExcept (o.getObjValAs? (List (List String)) "maps") do
    let [c, n, k, v] := m | err "bad map entry"
    let p ← ofExcept (Parse.contractId c)
    let want ← ofExcept (Parse.value v)
    let have_ := match s.map p n (← ofExcept (Parse.value k)) with
      | some v => Value.some v
      | none => Value.none
    if have_ != want then bad := s!"{c} {n} {k}: VM {short v}, Lean {short (reprStr have_)}" :: bad
  return bad

/-- The class of a runtime error, as `harness/vm.mjs` names it. -/
def errName : Err → String
  | .overflow => "overflow"
  | .underflow => "underflow"
  | .divByZero => "division by zero"
  | .unwrapPanic => "panic"
  | .arithmetic => "arithmetic"
  | .supply => "supply"
  | .check => "check"
  | .badName => "bad name"

/-- Whether the transfers and burns that a transaction left behind are those recorded, in order. -/
def sameMoves (j : Json) (s : State) : IO Bool := do
  let recorded {α} (key : String) (f : List String → IO α) : IO (List α) := do
    (← ofExcept (j.getObjValAs? (List (List String)) key)).mapM f
  let number (a : String) : IO Nat := match a.toNat? with | some n => pure n | none => err s!"bad amount {a}"
  let ft ← recorded "moved" fun
    | [who, asset, a] => do let (c, t) ← assetId asset; return (← ofExcept (Parse.contractId who), c, t, ← number a)
    | _ => err "bad token movement"
  let nft ← recorded "nftMoved" fun
    | [who, asset, i] => do let (c, t) ← assetId asset; return (← ofExcept (Parse.contractId who), c, t, ← ofExcept (Parse.value i))
    | _ => err "bad token movement"
  let stx ← recorded "stxMoved" fun
    | [who, a] => do return (← ofExcept (Parse.contractId who), ← number a)
    | _ => err "bad STX movement"
  return s.moved.reverse == ft && s.nftMoved.reverse == nft && s.stxMoved.reverse == stx

abbrev Block := List (String × Value)

def valuesOf (j : Json) : IO Block := do
  (← fields j).mapM fun (k, v) => do return (k, ← ofExcept (Parse.value (← ofExcept v.getStr?)))

/-- What the VM said about blocks and contracts, which the model takes as given. A step has either `block`, about the one block that the call
asks about, or `blocks`, about each that is new or has changed since the step before. -/
def given (old : Std.HashMap Nat Block) (j : Json) : IO (Chain × Std.HashMap Nat Block) := do
  let mut blocks := old
  if let some new := (j.getObjVal? "blocks").toOption then
    for (h, b) in ← fields new do
      let some h := h.toNat? | err s!"bad height {h}"
      blocks := blocks.insert h (← valuesOf b)
  let one ← match (j.getObjVal? "block").toOption with | some b => some <$> valuesOf b | none => pure none
  let some hashes := (j.getObjVal? "hashes").toOption | return ({}, blocks)
  let hashes ← (← fields hashes).mapM fun (c, v) => do return (← ofExcept (Parse.contractId c), ← ofExcept (Parse.value (← ofExcept v.getStr?)))
  let all := blocks
  let about (k : String) (h : Nat) : Option Value := (one <|> all[h]?).bind (·.lookup k)
  let num k h := match about k h with | some (.uint n) => n | _ => 0
  let bytes k h := match about k h with | some (.buff b) => b | _ => []
  return ({
    time := num "time", headerHash := bytes "headerHash", idHeaderHash := bytes "idHeaderHash"
    tenureTime := num "tenureTime", vrfSeed := bytes "vrfSeed", burnHash := bytes "burnHash"
    miner := fun h => match about "miner" h with | some (.principal p) => p | _ => .standard 0
    spendTotal := num "spendTotal"
    reward := fun h => match about "reward" h with | some (.uint n) => some n | _ => none
    burnHeader := fun h => match about "burnHeader" h with | some (.buff b) => some b | _ => none
    pox := fun h => match about "pox" h with
      | some (.tuple [(_, .list as), (_, .uint a)]) => some (as.filterMap fun
        | .tuple [(_, .buff h), (_, .buff v)] => some (h, v)
        | _ => none, a)
      | _ => none
    contractHash := fun p => match hashes.lookup p with | some (.buff b) => some b | _ => none }, blocks)

/-! ## What `clarity explore` says of the recorded calls -/

structure Explored where
  /-- The answers for the functions of the contracts so far, with how many contracts there were. -/
  known : List ((Nat × Principal × String) × Explore.Explored) := []
  /-- Calls whose one outcome was found and agrees, those where something that isn't followed decides, and those that contradict it. -/
  agree : Nat := 0
  unsure : Nat := 0
  /-- Refused for a type, which `explore` takes for granted. -/
  types : Nat := 0
  bad : List String := []
  functions : Nat := 0
  complete : Nat := 0

initialize exploring : IO.Ref (Option Explored) ← IO.mkRef none

/-- Exactly one outcome must be reached, with the VM's result, and with its state afterwards. `false` if something that isn't followed
decides, which can't be so when the answer is complete. -/
def judge (e : Explore.Explored) (w : World) (i : Explore.Inputs) (result : String) (j : Json) (people : List String) : IO (Except String Bool) := do
  let i := e.follow w depth i
  let said := e.reached i
  let undecided := said.filter (·.2.2 == none)
  -- only what isn't known can leave an outcome open
  if let some (out, _) := undecided.find? (!·.1.isOpen i) then
    let y : Show.Names := { short := Principal.text, self := i.sender }
    let facts := (out.when_.flatten.filter fun f => (f.t.value i).isNone).map fun f => short (Show.fact y f.t f.holds)
    return .error s!"it can't be decided whether {", ".intercalate facts.eraseDups}"
  match said.filter (·.2.2 == some true) with
  | [] => return if undecided.isEmpty && !e.cut then .error "none of the outcomes is reached" else .ok false
  | (_, some a, _) :: more =>
    if more.any (·.2.1 != some a) then return .error "a step aborts, and there is another outcome"
    if !undecided.isEmpty then return .ok false
    return if result == s!"abort: {errName a}" then .ok true else .error s!"a step ends with {errName a}, and the VM {short result}"
  | [(out, none, _)] =>
    -- as printed, the first that applies must be the same one
    let same := match (e.inOrder.map fun (o, ways) => (o, Explore.anyHolds ways i)).find? (·.2 != some false) with
      | some (o, some true) => o.result == out.result && o.store.log == out.store.log
      | some (o, none) => o.isOpen i
      | _ => false
    if !same && !(out.result matches .abort _) then return .error "the first outcome in order is another one"
    match out.result with
    | .abort a => return if result == s!"abort: {errName a}" then .ok true else .error s!"it says {errName a}, and the VM {short result}"
    | .val t | .ret t =>
      if result.startsWith "abort" then
        return if out.isOpen i then .ok false else .error s!"it says no abort, and the VM {result}"
      let some v := t.value i | return if !out.isOpen i then .error "its result can't be computed" else .ok false
      let want ← ofExcept (Parse.value result)
      if v != want then return .error s!"it says {short (reprStr v)}, and the VM {short result}"
      let some s := out.after i | return if !out.isOpen i then .error "its state can't be computed" else .ok false
      let bad ← compareState people (← ofExcept (j.getObjVal? "observe")) s
      if let some m := out.moved i then unless ← sameMoves j m do return .error "other tokens or STX move"
      return if bad.isEmpty then .ok true else .error (" ".intercalate bad)
  | l => return .error s!"{l.length} outcomes at once"

def tryExplore (w : World) (c : Principal) (f : String) (fd : FnDef) (args : List Value) (sender : Principal) (s : State) (result : String) (j : Json)
    (people : List String) : IO Unit := do
  let some x ← exploring.get | return
  let key := (w.length, c, f)
  let (e, x) := match x.known.find? (·.1 == key) with
    | some (_, e) => (e, x)
    | none =>
      let e := Explore.explore w c f
      (e, { x with known := (key, e) :: x.known, functions := x.functions + 1, complete := x.complete + if e.complete then 1 else 0 })
  let x := match ← judge e w { args := fd.params.zip args, sender, caller := sender, state := s } result j people with
    | .ok true => { x with agree := x.agree + 1 }
    | .ok false => { x with unsure := x.unsure + 1 }
    -- one owner moves more in it than the VM can add up, which explore leaves out
    | .error m => if c.text.endsWith ".rules" && f == "around" && result == "abort: overflow" then { x with unsure := x.unsure + 1 } else
      -- harness/types.clar makes values that are longer than their declared type
      if result == "abort: check" && (!takes fd.types args || c.text.endsWith ".types") then { x with types := x.types + 1 } else { x with bad := s!"{c.text}.{f}: {m}" :: x.bad }
  exploring.set (some x)

/-! ## What `clarity post-conditions` says of the recorded calls -/

structure Paid where
  known : List ((Nat × Principal × String) × Except String Explore.Payments) := []
  /-- Functions that a call was seen to pay in, and those of them with a suggestion. -/
  payers : List (Principal × String) := []
  told : List (Principal × String) := []
  /-- Successful calls that the chain would let through, and those without a suggestion. -/
  pass : Nat := 0
  without : Nat := 0
  /-- Amounts in these calls that are as low as they can be, and higher ones. -/
  tight : Nat := 0
  loose : Nat := 0
  bad : List String := []

initialize paying : IO.Ref (Option Paid) ← IO.mkRef none

/-- The recorded movements of a step. -/
def recordedMoves (j : Json) (s : State) : IO State := do
  let rows (key : String) : IO (List (List String)) := ofExcept (j.getObjValAs? (List (List String)) key)
  let number (a : String) : IO Nat := match a.toNat? with | some n => pure n | none => err s!"bad amount {a}"
  let moved ← (← rows "moved").mapM fun
    | [who, asset, a] => do let (c, t) ← assetId asset; return (← ofExcept (Parse.contractId who), c, t, ← number a)
    | _ => err "bad token movement"
  let nftMoved ← (← rows "nftMoved").mapM fun
    | [who, asset, i] => do let (c, t) ← assetId asset; return (← ofExcept (Parse.contractId who), c, t, ← ofExcept (Parse.value i))
    | _ => err "bad token movement"
  let stxMoved ← (← rows "stxMoved").mapM fun
    | [who, a] => do return (← ofExcept (Parse.contractId who), ← number a)
    | _ => err "bad STX movement"
  return { s with moved, nftMoved, stxMoved }

def tryPayments (w : World) (c : Principal) (f : String) (fd : FnDef) (args : List Value) (sender : Principal) (s : State) (result : String) (j : Json) : IO Unit := do
  let some x ← paying.get | return
  unless fd.kind = .pub && result.startsWith "(ok" do return
  let key := (w.length, c, f)
  let (told, x) := match x.known.find? (·.1 == key) with
    | some (_, t) => (t, x)
    | none => let t := Explore.payments w c f; (t, { x with known := (key, t) :: x.known })
  let went ← recordedMoves j s
  let pays := !(went.moved.isEmpty && went.nftMoved.isEmpty && went.stxMoved.isEmpty)
  let note (l : List (Principal × String)) := if pays && !l.contains (c, f) then (c, f) :: l else l
  let x := { x with payers := note x.payers }
  paying.set <| some <| match told with
    | .error _ => { x with without := x.without + 1 }
    | .ok t =>
      let inputs : Explore.Inputs := { args := fd.params.zip args, sender, caller := sender, state := s }
      let limits := Explore.limits t.list inputs
      let x := { x with told := note x.told }
      if !t.succeeds then { x with bad := s!"{c.text}.{f}: it says that it never succeeds" :: x.bad } else
      if Explore.missed t.list inputs then { x with bad := s!"{c.text}.{f}: it doesn't say that two payers can be one address" :: x.bad } else
      match Explore.refuses limits went with
      | some why => { x with bad := s!"{c.text}.{f}: {why}" :: x.bad }
      | none =>
        -- one lower must be refused where it is reached
        let lower := limits.filterMap fun | .amount a p n e => if n = 0 then none else some (Explore.Limit.amount a p (n - 1) e) | _ => none
        let (tight, loose) := lower.partition fun | .amount a p n _ => (Explore.broken [.amount a p n false] went).isSome | _ => false
        { x with pass := x.pass + 1, tight := x.tight + tight.length, loose := x.loose + loose.length }

def runStep (r : Run) (j : Json) : IO Run := do
  let time ← nat j "time"
  let height ← nat j "height"
  let burnHeight ← nat j "burn"
  let tenureHeight ← nat j "tenure"
  let (chain, blocks) ← given r.blocks j
  let s := { r.state with chain, time, height, burnHeight, tenureHeight, events := [], moved := [], nftMoved := [], stxMoved := [] }
  let kind ← str j "kind"
  let mut world := r.world
  let mut noted := r.noted
  let mut sites := r.sites
  let mut bad : List String := []
  let mut next := s
  let mut what := kind
  match kind with
  | "deploy" | "present" =>
    let id ← str j "id"
    what := s!"deploy {id}"
    let src ← IO.FS.readFile (← str j "file")
    let c ← ofExcept ((Parse.contract (← ofExcept (Parse.contractId id)) (← ofExcept (j.getObjValAs? Nat "version")) src).mapError (s!"{id}: " ++ ·))
    world := world ++ [c]
    if let .error e := c.check world then bad := [s!"check: {e}"]
    let (c', sites') := (rewriteContract c).run sites
    noted := noted ++ [c']
    sites := sites'
    match deploy world depth c s with
    | .ok _ s' =>
      next := s'
      -- the network set this one up before the trace started
      if kind == "present" then for (n, v) in ← fields (← ofExcept ((← ofExcept (j.getObjVal? "observe")).getObjVal? "vars" >>= (·.getObjVal? id))) do
        next := next.setVar c.id n (← ofExcept (Parse.value (← ofExcept v.getStr?)))
    | .abort e _ => bad := s!"deployment aborts ({reprStr e})" :: bad
    | .ret v _ => bad := s!"deployment returns early ({short (reprStr v)})" :: bad
    | .stuck w => bad := s!"deployment is stuck: {reprStr w}" :: bad
  | "mint" =>
    let (p, t) ← assetId (← str j "token")
    let who ← ofExcept (Parse.contractId (← str j "to"))
    let a ← nat j "amount"
    next := (s.setFt p t who (s.ft p t who + a)).setSupply p t (s.supply p t + a)
  | _ =>
    let fn ← str j "fn"
    let args ← (← ofExcept (j.getObjValAs? (List String) "args")).mapM fun a => ofExcept (Parse.value a)
    let result ← str j "result"
    let shown ← ofExcept (j.getObjValAs? (List String) "args")
    what := s!"{fn} {shown}"
    let sender ← ofExcept (Parse.contractId (← str j "sender"))
    let contract ← ofExcept (Parse.contractId (← str j "contract"))
    -- a read-only function can be asked from outside a transaction
    let out := match world.find contract fn with
      | some ⟨.readOnly, _, _, _⟩ => callN world depth true ⟨sender, sender, sender⟩ contract fn args s
      | _ => transact world depth sender contract fn args s
    -- a noted run needs more depth, since each note is a call
    let again := callNoted noted sites (8 * depth) true ⟨sender, sender, sender⟩ contract fn args s
    match out with
    | .ok v s' =>
      next := s'
      if result.startsWith "abort" then bad := [s!"result: VM {result}, Lean returns {short (reprStr v)}"]
      else if v != (← ofExcept (Parse.value result)) then
        bad := [s!"result: VM {short result}, Lean {short (reprStr v)}"]
      let want ← (← ofExcept (j.getObjValAs? (List String) "events")).mapM fun e => ofExcept (Parse.value e)
      if s'.events.reverse != want then bad := s!"print events differ" :: bad
      unless ← sameMoves j s' do bad := s!"movements of tokens or STX differ" :: bad
    | .abort e _ => if result != s!"abort: {errName e}" then bad := [s!"result: VM {short result}, Lean aborts ({reprStr e})"]
    | .stuck w => bad := [s!"model is stuck: {reprStr w}"]
    | .ret _ _ => bad := ["early return escaped a function"]
    if (Out.result s again).1 != (Out.result s out).1 then bad := "the noted run differs" :: bad
  if kind == "call" then if let some fd := r.world.find (← ofExcept (Parse.contractId (← str j "contract"))) (← str j "fn") then
    tryExplore r.world (← ofExcept (Parse.contractId (← str j "contract"))) (← str j "fn") fd (← (← ofExcept (j.getObjValAs? (List String) "args")).mapM fun a => ofExcept (Parse.value a))
      (← ofExcept (Parse.contractId (← str j "sender"))) s (← str j "result") j r.people
    if (← paying.get).isSome then
      tryPayments r.world (← ofExcept (Parse.contractId (← str j "contract"))) (← str j "fn") fd (← (← ofExcept (j.getObjValAs? (List String) "args")).mapM fun a => ofExcept (Parse.value a))
        (← ofExcept (Parse.contractId (← str j "sender"))) s (← str j "result") j
  bad := bad ++ (← compareState r.people (← ofExcept (j.getObjVal? "observe")) next)
  let named := bad.map fun m => s!"step {r.steps} ({short what}): {m}"
  return { world, state := next, steps := r.steps + 1, mismatches := r.mismatches ++ named, noted, sites, people := r.people, blocks }

/-! ## The official parser -/

def compareAst (f : String) (j : Json) : IO Bool := do
  let mut bad : List String := []
  let mut n := 0
  for c in ← ofExcept (j.getObjValAs? (List Json) "contracts") do
    let id ← str c "id"
    let src ← IO.FS.readFile (← str c "file")
    let deployer := principalCode (← ofExcept (Parse.contractId id))
    let read ← ofExcept ((Parse.readAll src.toList).mapError (s!"{id}: " ++ ·))
    let ours ← ofExcept ((read.mapM (Parse.Sx.show deployer ·)).mapError (s!"{id}: " ++ ·))
    let order ← ofExcept (c.getObjValAs? (List Nat) "order")
    let found := Parse.order ((← ofExcept (Parse.readLines src.toList)).map (·.2))
    if found != order then bad := bad ++ [s!"{id}: the VM's order is {order}, Lean's {found}"]
    let theirs ← ofExcept (c.getObjValAs? (List String) "forms")
    if ours.length != theirs.length then bad := bad ++ [s!"{id}: VM reads {theirs.length} definitions, Lean {ours.length}"]
    for (a, b) in ours.zip theirs do
      n := n + 1
      if a != b then bad := bad ++ [s!"{id}: VM {short b}, Lean {short a}"]
  IO.println s!"{f}: {n} definitions, {bad.length} mismatches"
  for m in bad.take 4 do IO.println s!"  {m}"
  return bad.isEmpty && n > 0

/-! ## Contracts that must not load -/

def compareRefused (f : String) (j : Json) : IO Bool := do
  let cases ← ofExcept (j.getObjValAs? (List Json) "cases")
  let mut bad : List String := []
  for c in cases do
    match Parse.contract (← ofExcept (Parse.contractId (← str c "id"))) (← ofExcept (c.getObjValAs? Nat "version")) (← str c "src") with
    | .ok _ => bad := bad ++ [s!"{← str c "why"}: Lean loads it, and the VM gives {← str c "vm"}"]
    | .error e => unless e.contains (← str c "says") do bad := bad ++ [s!"{← str c "why"}: refused for another reason: {e}"]
  IO.println s!"{f}: {cases.length} contracts to refuse, {bad.length} mismatches"
  for m in bad do IO.println s!"  {m}"
  return bad.isEmpty && !cases.isEmpty

/-! ## What was reached -/

def nameOf : Principal → String
  | .contract _ n => n
  | _ => ""

/-- Functions whose every branch must be reached, by contract. Whatever they call by name is a target too; a call
through a trait has to be listed. -/
abbrev Targets := List (String × List String)

/-- The worlds seen, by trace mode, with what was reached at each of their sites. -/
abbrev Reached := List (String × Targets × World × Array Site × Std.HashMap Nat (List String))

def Reached.add (r : Reached) (mode : String) (ts : Targets) (w : World) (sites : Array Site)
    (new : Std.HashMap Nat (List String)) : Reached :=
  match r with
  | [] => [(mode, ts, w, sites, new)]
  | (m, ts', w', s', old) :: rest =>
    if m == mode then  -- `replayFile` has checked that the targets are the same
      (m, ts', w', s', new.fold (fun acc k v => acc.insert k ((acc.getD k [] ++ v).eraseDups)) old) :: rest
    else (m, ts', w', s', old) :: Reached.add rest mode ts w sites new

/-- The outcomes a branching value can have, judged from one that was seen. -/
def outcomes (form : String) (seen : List String) : List String :=
  if form == "if" then ["true", "false"]
  else if seen.contains "ok" || seen.contains "err" || form == "as-contract?" || form == "restrict-assets?" || form == "unwrap-err!" then ["ok", "err"]
  else if seen.contains "some" || seen.contains "none" then ["some", "none"]
  else ["reached"]

def missing (r : Reached) (builtins : Bool) : List String := Id.run do
  let mut out := []
  for (_, ts, w, sites, hits) in r do
    let entries := w.flatMap fun c =>
      ((ts.lookup (nameOf c.id)).getD []).map fun f => (c.id, f)
    let targets := reach w entries []
    for h : i in [0:sites.size] do
      let s := sites[i]
      if let .see form := s.kind then
        if targets.contains (s.contract, s.fn) then
          -- number sites of the same function that read alike
          let same := (sites.toList.take i).countP fun t =>
            decide (t.contract = s.contract) && t.fn == s.fn && t.text == s.text &&
              (match t.kind with | .see f => f == form | _ => false)
          let text := if same = 0 then s.text else s!"{s.text} #{same + 1}"
          let seen := hits.getD i []
          for o in outcomes form seen do
            unless seen.contains o do out := out ++ [s!"{nameOf s.contract}.{s.fn} {form} {text}: {o}"]
  if builtins then for (name, all) in opOutcomes do
    let mut seen : List String := []
    for (_, _, _, sites, hits) in r do
      for (i, os) in hits do
        if let some ⟨_, _, .op o, _⟩ := sites[i]? then if opName o == name then seen := seen ++ os
    for o in all do unless seen.contains o do out := out ++ [s!"built-in {name}: {o}"]
  return out

/-- Compare what was not reached with the list of what is known to be unreachable, and why. -/
def reportReached (r : Reached) (file : String) (builtins : Bool) : IO Bool := do
  let known ← fields (← ofExcept (Json.parse (← IO.FS.readFile file)))
  let left := missing r builtins
  let new := left.filter fun m => (known.lookup m).isNone
  let stale := known.filter fun (k, _) => !left.contains k
  IO.println s!"not reached: {new.length} unexplained, {left.length - new.length} explained in {file}"
  for m in new do IO.println s!"  {m}"
  for (k, _) in stale do IO.println s!"  explained but reached: {k}"
  return new.isEmpty && stale.isEmpty

/-- The start of a trace, before its first step. -/
def startRun (j : Json) : IO Run := do
  let people ← ofExcept (j.getObjValAs? (List String) "people")
  let start ← (← fields (← ofExcept (j.getObjVal? "stx"))).mapM fun (w, v) => do
    let some a := (← ofExcept v.getStr?).toNat? | err "bad balance"
    return (← ofExcept (Parse.contractId w), a)
  let stxSupply := (← ofExcept (j.getObjValAs? (Option String) "stxSupply")).bind (·.toNat?) |>.getD 0
  return { state := { Parse.emptyState with stxSupply, stx := fun p => (start.lookup p).getD 0 }, people }

/-! ## Random programs, and random calls to real contracts -/

/-- An error without the names and numbers of one contract. -/
def reason (e : String) : String :=
  let word (w : String) : String := if w.any Char.isDigit then "_" else w
  short (" ".intercalate ((e.splitOn " ").map word))

/-- Replays programs that have nothing to do with each other. One that the loader refuses is counted by reason; any other
difference is a failure. For generated ones (`fuzz`) so is refusing many, since then they test little. -/
def replayFuzz (f : String) (fuzz : Bool) (j : Json) (reached : IO.Ref Reached) : IO Bool := do
  let mut refused : List (String × String × Nat) := []
  let mut bad := 0
  let mut calls := 0
  let programs ← ofExcept (j.getObjValAs? (List Json) "programs")
  for p in programs do
    let name ← str p "program"
    let mut r ← startRun p
    exploring.modify (·.map ({ · with known := [] }))
    paying.modify (·.map ({ · with known := [] }))
    hits.set {}
    let mut load := none
    for step in ← ofExcept (p.getObjValAs? (List Json) "steps") do
      if load.isSome || !r.mismatches.isEmpty then break  -- after the first difference the states differ too
      let deploys := (← str step "kind") != "call"
      if deploys then
        let c := Parse.contract (← ofExcept (Parse.contractId (← str step "id"))) (← ofExcept (step.getObjValAs? Nat "version")) (← IO.FS.readFile (← str step "file"))
        if let .error e := c.bind fun c => c.check (r.world ++ [c]) then load := some e
      if load.isNone then
        r ← try runStep r step catch e => pure { r with mismatches := [s!"step {r.steps}: can't replay: {e}"] }
        unless deploys do calls := calls + 1
    if let some e := load then
      let why := reason e
      let (n, first) := match refused.find? (·.1 == why) with | some (_, first, n) => (n, first) | none => (0, name)
      refused := (why, first, n + 1) :: refused.filter (·.1 != why)
    unless r.mismatches.isEmpty do
      bad := bad + 1
      IO.println s!"  program {name}:"
      for m in r.mismatches.take 3 do IO.println s!"    {m}"
    reached.modify (·.add s!"fuzz {name}" [] r.world r.sites (← hits.get))
  let lost := (refused.map (·.2.2)).sum
  IO.println s!"{f}: {programs.length} programs, {calls} calls, {bad} programs with a mismatch, {lost} refused by the loader"
  for (why, first, n) in refused.mergeSort (fun a b => a.2.2 ≥ b.2.2) do IO.println s!"  refused {n}, such as {first}: {why}"
  return bad == 0 && (!fuzz || calls > 0 && 2 * lost < programs.length)

/-! ## Real contracts -/

/-- For each contract: whether we read it as the official parser does, and what the loader says. One line
of JSON each, which `harness/corpus.mjs report` counts. The contracts are in order of deployment. -/
def readCorpus (j : Json) : IO Unit := do
  let mut world : World := []
  for c in ← ofExcept (j.getObjValAs? (List Json) "contracts") do
    let id ← str c "id"
    let src ← IO.FS.readFile (← str c "file")
    let me ← ofExcept (Parse.contractId id)
    let read := Parse.readLines src.toList
    let tree := match read, c.getObjValAs? (List String) "forms", c.getObjValAs? (List Nat) "order" with
      | .error e, _, _ => s!"can't read: {e}"
      | .ok xs, .ok theirs, .ok order => match xs.mapM (Parse.Sx.show (principalCode me) ·.2.plain) with
        | .error e => s!"can't show: {e}"
        | .ok ours => match (ours.zip theirs).find? (fun p => p.1 != p.2) with
          | some (a, b) => s!"differs: VM {short b}, Lean {short a}"
          | none => if ours.length != theirs.length then "differs in length" else if Parse.order (xs.map (·.2)) != order then "differs in order" else "same"
      | _, _, _ => "no tree from the VM"
    let version ← ofExcept (c.getObjValAs? Nat "version")
    let load := Parse.contract me version src
    let says := match load with
      | .error e => e
      | .ok k => match k.check (world ++ [k]) with | .ok _ => "loads" | .error e => s!"in its world: {e}"
    if let .ok k := load then world := world ++ [k]
    IO.println (Json.mkObj [("id", id), ("tree", tree), ("load", says)]).compress

def replayFile (f : String) (reached : IO.Ref Reached) : IO Bool := do
  let j ← ofExcept (Json.parse (← IO.FS.readFile f))
  let mode ← str j "mode"
  if mode == "ast" then return ← compareAst f j
  if mode == "refused" then return ← compareRefused f j
  if mode == "fuzz" || mode == "real" then return ← replayFuzz f (mode == "fuzz") j reached
  if mode == "corpus" then readCorpus j; return true
  let mut r ← startRun j
  exploring.modify (·.map ({ · with known := [] }))
  paying.modify (·.map ({ · with known := [] }))
  let targets ← (← fields (← ofExcept (j.getObjVal? "targets"))).mapM fun (c, fs) =>
    return (c, ← ofExcept (fromJson? (α := List String) fs))
  for (c, fs) in targets do for fn in fs do
    unless (← ofExcept (j.getObjValAs? (List Json) "steps")).any (fun s =>
        (s.getObjValAs? String "kind").toOption == some "call" && (s.getObjValAs? String "fn").toOption == some fn &&
        ((s.getObjValAs? String "contract").toOption.map fun id => (id.splitOn ".").getLastD "") == some c) do
      err s!"{f}: target {c}.{fn} is never called"
  if let some (_, ts, _) := (← reached.get).find? (·.1 == mode) then
    unless ts == targets do err s!"{f}: other traces of mode {mode} have different targets"
  hits.set {}
  for step in ← ofExcept (j.getObjValAs? (List Json) "steps") do
    r ← runStep r step
  reached.modify (·.add mode targets r.world r.sites (← hits.get))
  IO.println s!"{f}: {r.steps} steps, {r.mismatches.length} mismatches"
  for m in r.mismatches.take 4 do IO.println s!"  {m}"
  return r.mismatches.isEmpty && r.steps > 0

/-- Replays the traces. `--unreached file.json` also fails if they miss a branch of a target function that the file
doesn't explain. `--builtins` asks the same of every outcome of every built-in. `--explore` also compares the calls with what `clarity explore`
says of the functions. -/
def main (args : List String) : IO UInt32 := do
  let mut files := args
  let mut list := none
  if let "--unreached" :: f :: rest := files then list := some f; files := rest
  if let "--explore" :: rest := files then files := rest; exploring.set (some {})
  if let "--post-conditions" :: rest := files then files := rest; paying.set (some {})
  let builtins := files.head? == some "--builtins"
  if builtins then files := files.drop 1
  if (builtins && list.isNone) || files.any (·.startsWith "--") then
    err "usage: replay [--unreached file.json [--builtins]] trace.json …"
  let reached ← IO.mkRef []
  let mut good := !files.isEmpty
  for f in files do
    let fine ← try replayFile f reached catch e => do IO.println s!"{f}: can't replay: {e}"; pure false
    good := fine && good
  if let some x ← exploring.get then
    IO.println s!"explore: {x.functions} functions, {x.complete} of them complete; {x.agree} calls agree, {x.unsure} depend on what isn't followed, {x.types} have a value of another type, {x.bad.length} contradict it"
    for m in x.bad.take 12 do IO.println s!"  {short m}"
    good := good && x.bad.isEmpty && 0 < x.agree
  if let some x ← paying.get then
    IO.println s!"post-conditions: {x.pass} calls pass, {x.without} without a suggestion, {x.bad.length} refused; {x.tight} amounts exact, {x.loose} higher than needed"
    for (p, f) in x.payers do IO.println s!"  {if x.told.contains (p, f) then "with" else "without"} {p.text}.{f}"
    for m in x.bad.take 12 do IO.println s!"  BAD {short m}"
    good := good && x.bad.isEmpty && 0 < x.pass
  if let some f := list then good := (← reportReached (← reached.get) f builtins) && good
  return if good then 0 else 1
