import Clarity.Prove
import Clarity.Parse

/-!
# Calls that break a property

Tries short random runs in the model: deploy the contracts, then make calls that succeed, and ask the property after each. The values are
those that the contracts name and a few others, since these are what conditions compare with. What it finds is only as good as the model,
so `harness/prove.mjs` makes the same calls on the VM.
-/
namespace Clarity.Prove
open Clarity

structure Call where
  target : Principal
  fn : String
  args : List Value
  /-- An account, or a contract that isn't here and acts for itself. -/
  sender : Principal
  height : Nat

structure Broken where
  calls : List Call
  /-- The arguments for which the property isn't true then. -/
  args : List Value
  /-- Who runs it, if it's a test, and the public function of the same contract in the place of `any-call`. -/
  sender : Principal := .standard 0
  any : Option (String × List Value) := none

partial def literals (e : Expr) : List Value := (match e with | .lit v => [v] | _ => []) ++ (children e).flatMap literals

partial def parts_ : Value → List Value
  | v@(.some a) | v@(.ok a) | v@(.err a) => v :: parts_ a
  | v@(.list vs) => v :: vs.flatMap parts_
  | v@(.tuple fs) => v :: fs.flatMap (parts_ ·.2)
  | v => [v]

structure Pool where
  values : List Value
  people : List Principal
  senders : List Principal

def users : List Principal := ["ST1SJ3DTE5DN7X54YDH5D64R3BCB6A2AG2ZQ8YPD5", "ST2CY5V39NHDPWSXMW9QDT3HC3GD6Q6XX4CFRK9AG"].filterMap fun s =>
  match Parse.value s!"'{s}" with | .ok (.principal p) => some p | _ => none

def Pool.of (w : World) : Pool :=
  let named := (w.flatMap fun c => (c.init.map (·.2) ++ c.fns.map (·.2.body)).flatMap literals).flatMap parts_
  let own := w.flatMap fun c => [.standard (principalCode c.id), c.id]
  let people := (own ++ users ++ named.filterMap fun | .principal p => some p | _ => none).eraseDups
  -- nobody has the keys of a contract that is here
  let senders := people.filter fun p => (w.contract p).isNone
  { values := (named ++ [0, 1, 2, 5, 10, 100, 1000, 1000000, 1000000000000, maxUint].map Value.uint ++ [0, 1, -1, 1000, maxInt, minInt].map Value.int).foldl (fun l v => if l.any (· == v) then l else v :: l) []
    people, senders }

abbrev R := StateM StdGen
def pick {α : Type} [Inhabited α] (l : List α) : R α := do
  let n ← modifyGet fun g => randNat g 0 (l.length - 1)
  return l.getD n default
def chance (n : Nat) : R Bool := return (← modifyGet fun g => randNat g 1 n) = 1

partial def Pool.value (o : Pool) (used : List Value) (t : Shape) : R Value := do
  let own := used.filter t.holds
  if !own.isEmpty && (← chance 2) then return ← pick own
  let known := o.values.filter t.holds
  let simple := t matches .uint | .int | .principal | .trait _
  if !known.isEmpty && (← chance (if simple then 2 else 4)) then return ← pick known
  match t with
  | .uint => return .uint (← pick [0, 1, 2, 3, 5, 10, 100, 1000, 1000000])
  | .int => return .int (← pick [0, 1, -1, 2, 100])
  | .bool => return .bool (← chance 2)
  | .principal => return .principal (← pick o.people)
  | .trait _ => return .principal (← pick (o.people.filter fun | .contract .. => true | _ => false))
  | .ascii n => return .ascii ((← pick ["", "a", "bc"]).take n).toString
  | .utf8 n => return .utf8 ((← pick ["", "a", "bc"]).take n).toString
  | .buff n => return .buff ((← pick [[], [0], [1, 2], List.replicate 20 0, List.replicate 32 1]).take n)
  | .opt t => if ← chance 3 then return .none else return .some (← o.value used t)
  | .resp a b => if ← chance 2 then return .ok (← o.value used a) else return .err (← o.value used b)
  | .list n t => return .list (← (List.range (min n (← pick [0, 1, 1, 2, 3]))).mapM fun _ => o.value used t)
  | .field n t rest => match ← o.value used rest, ← o.value used t with
    | .tuple fs, v => return .tuple ((n, v) :: fs)
    | v, _ => return v
  | .nil => return .tuple []

def depth : Nat := 64

def first : State := { var _ _ := none, map _ _ _ := none, ft _ _ _ := 0, supply _ _ := 0, stx := fun | .standard _ => 100000000000000 | _ => 0, stxSupply := 1000000000000000
                       moved := [], events := [], time := 1700000000, height := 10, burnHeight := 1000, tenureHeight := 10 }

/-- The contracts, each after those that it needs. -/
def inOrder (w : World) : World := (w.map fun c => (c, (below w c.id).length)).mergeSort (·.2 ≤ ·.2) |>.map (·.1)

/-- The state after deployment. What depends on a contract that isn't
here is left out; if that matters, the calls fail here or on the VM. -/
def setUp (w : World) : Option State := (inOrder w).foldlM (init := first) fun s c => match deploy w depth c s with
  | .ok _ s => some s
  | .stuck _ => some <| c.init.foldl (init := s) fun s i => match deploy w depth { c with init := [i] } s with | .ok _ s => s | _ => s
  | _ => none

/-- Is it not true? If the model can't tell, such as when it asks a contract that isn't here, that doesn't count. -/
def Property.fails (q : Property) (w : World) (args : List Value) (s : State) : Bool :=
  match callN w depth true ⟨users.headD (.standard 0), users.headD (.standard 0), users.headD (.standard 0)⟩ q.self q.called args s with | .ok v _ => v != .bool true | .stuck _ => false | _ => true

/-- The start of a transaction. -/
def fresh_ (s : State) (height : Nat) : State :=
  { s with height, tenureHeight := height, burnHeight := 1000 + height, time := 1700000000 + 600 * height, moved := [], nftMoved := [], stxMoved := [], events := [] }

/-- The height at which a test runs after these calls. -/
def after_ (calls : List Call) : Nat := (calls.map (·.height)).foldl max 10 + 1

/-- Does it break the property in this state? An error breaks a test. An abort may come from what it calls, so it says nothing. -/
def Broken.shows (b : Broken) (w : World) (q : Property) (s : State) : Bool :=
  if !q.isTest then q.fails w b.args s else
    let w := match b.any with
      | none => w
      | some (f, args) => w.map fun c => if c.id ≠ q.self then c else { c with fns := c.fns.map fun (n, fd) =>
          (n, if n = "any-call" then { fd with body := .seq (.call f (args.map .lit)) (.lit (.bool true)) } else fd) }
    match callN w depth false ⟨b.sender, b.sender, q.self⟩ q.self q.called b.args (fresh_ s (after_ b.calls)) with
    | .ok (.err _) _ => true
    | _ => false

/-- Make the call, if it succeeds. -/
def Call.run (c : Call) (w : World) (s : State) : Option State :=
  match transact w depth c.sender c.target c.fn c.args (fresh_ s c.height) with
  | .ok (.ok _) s => some s
  | _ => none

def stillBroken (w : World) (q : Property) (s : State) (b : Broken) : Bool := match b.calls.foldlM (fun s c => c.run w s) s with
  | some s => b.shows w q s
  | none => false

/-- Leave out the calls that aren't needed. -/
def shorten (w : World) (q : Property) (s : State) (b : Broken) : Broken := (List.range b.calls.length).reverse.foldl (init := b) fun b i =>
  let less := { b with calls := b.calls.eraseIdx i }
  if stillBroken w q s less then less else b

/-- Can one of the calls come back to a function that is still running? The VM refuses that, and the model doesn't. -/
def Broken.returns (b : Broken) (w : World) : Bool := b.calls.any fun c =>
  (reached w 1000 [(c.target, c.fn)] []).any fun (p, f) => (w.find p f).any fun fd => (reached w 1000 (fd.body.calls w p) []).contains (p, f)

def search (w : World) (qs : List Property) (seed runs : Nat) : List (String × Broken) := Id.run do
  let some s0 := setUp w | return []
  let o := Pool.of w
  let fns := w.flatMap fun c => c.fns.filterMap fun (n, f) => if f.kind = .pub then some (c.id, n, f.types) else none
  let mut g := mkStdGen seed
  let mut found : List (String × Broken) := []
  for r in [0:runs] do
    let open_ := qs.filter fun q => found.all (·.1 ≠ q.name)
    if open_.isEmpty then break
    let mut s := s0
    let mut calls : List Call := []
    let mut used : List Value := []
    for i in [0:3 + r % 12] do
      if !fns.isEmpty && (i ≠ 0) then
        let ((c, vs), g') := (do
          let (p, n, ts) ← pick fns
          let args ← ts.mapM (o.value used)
          return (({ target := p, fn := n, args, sender := ← pick o.senders, height := 10 + i } : Call), args) : R (Call × List Value)).run g
        g := g'
        match c.run w s with
        | none => continue
        | some t => s := t; calls := calls ++ [c]; used := (.principal c.sender :: vs.flatMap parts_ ++ used).take 60
      for q in open_ do
        if found.any (·.1 = q.name) then continue
        let own := if q.isTest && (w.contract q.self).any anyCall && 0 < asks q.fn.body && !asksAs q.fn.body then fns.filter (·.1 = q.self) else []
        for _ in [0:if q.isTest then 6 else if q.fn.types.isEmpty then 1 else 4] do
          let (b, g') := (do
            let args ← q.fn.types.mapM (o.value used)
            if !q.isTest then return { calls, args }
            let used := args.flatMap parts_ ++ used
            let any ← if own.isEmpty then pure none else do
              let (_, n, ts) ← pick own
              pure (some (n, ← ts.mapM (o.value used)))
            return { calls, args, any, sender := ← pick (o.senders.filter (· matches .standard _)) } : R Broken).run g
          g := g'
          if b.shows w q s then
            found := (q.name, shorten w q s0 b) :: found
            break
  return found

end Clarity.Prove
