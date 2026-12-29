import Clarity.StandIn

/-!
# Calls that break a property

Tries runs in the model: deploy the contracts, then make calls that succeed, and ask the property after each. First come short random ones,
then a search for each property that is still open. The values are those that the contracts name and a few others, since these are what conditions compare with. What it finds is only as good as the model,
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
  /-- The height at which it runs. -/
  height : Nat := 11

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

/-! ## Sums

The storage of the model can't be listed. So here the contracts take a note of each key under which they store something. -/

/-- Nobody else can print a tuple with such a field. -/
def noteName : String := " key"

/-- The same, but it takes these notes for the maps in `cells`. -/
partial def noting (cells : List Cell) (p : Principal) (e : Expr) : Expr :=
  let go := noting cells p
  match e with
  | .op o es => match o, es.map go with
    | .mapSet n _ _, k :: rest | .mapInsert n _ _, k :: rest =>
      if !cells.contains (.map p n) then .op o (k :: rest) else
        .let1 noteName k (.seq (.op .print [.tuple [noteName, "contract", "map"] [.var noteName, .lit (.principal p), .lit (.ascii n)]]) (.op o (.var noteName :: rest)))
    | _, es => .op o es
  | .lit _ | .var _ => e
  | .ret e => .ret (go e) | .tryE e => .tryE (go e) | .asSelf e => .asSelf (go e) | .filter f e => .filter f (go e)
  | .let1 n a b => .let1 n (go a) (go b) | .seq a b => .seq (go a) (go b)
  | .unwrapE a b => .unwrapE (go a) (go b) | .unwrapErrE a b => .unwrapErrE (go a) (go b) | .fold f a b => .fold f (go a) (go b)
  | .ite a b c => .ite (go a) (go b) (go c) | .matchOpt a x b c => .matchOpt (go a) x (go b) (go c) | .matchRes a x b y c => .matchRes (go a) x (go b) y (go c)
  | .tuple ns es => .tuple ns (es.map go) | .call f es => .call f (es.map go) | .callContract q f es => .callContract q f (es.map go)
  | .callTrait n t f es => .callTrait n t f (es.map go) | .map f es => .map f (es.map go)
  | .asContract ks es b => .asContract ks (es.map go) (go b) | .restrict o ks es b => .restrict (go o) ks (es.map go) (go b)

/-- Only what is needed for the sums that these properties use. -/
def noted (w : World) (qs : List Property) : World :=
  let cells := qs.flatMap (·.sums.flatMap (·.cells))
  if cells.isEmpty then w else w.map fun c => { c with init := c.init.map fun (n, e) => (n, noting cells c.id e), fns := c.fns.map fun (n, f) => (n, { f with body := noting cells c.id f.body }) }

def noteOf : Value → Option (Cell × Value)
  | .tuple fs => do
    let k ← fs.lookup noteName
    let (some (.principal p), some (.ascii m)) := (fs.lookup "contract", fs.lookup "map") | none
    return (.map p m, k)
  | _ => none

/-- The arguments for which there may be something to add up in this state, which a `noted` world has left. -/
def choices (s : Explore.Sum) (st : State) : List (List Value) :=
  (st.events.filterMap noteOf).foldl (init := []) fun l (c, k) =>
    if !s.cells.contains c then l else match (s.touched c (Explore.lit k)).bind (·.mapM (·.val)) with
      | some args => if l.any (· == args) then l else args :: l
      | none => l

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

/-- The state after deployment, or the contract whose deployment fails. What asks a contract that isn't here is left out, if neither it nor
a call back can change anything; otherwise there is no telling. -/
def deployAll_ (w : World) : Except (Option Principal) State := do
  let mut s := first
  let mut there : World := []
  for c in inOrder w do
    match deploy w depth c s with
    | .ok _ t => s := t
    | .stuck _ =>
      let back := there.flatMap fun d => (d.fns.filter (·.2.kind = .pub)).flatMap fun (f, _) => Explore.loopCells w d.id f
      for (n, e) in c.init do
        match deploy w depth { c with init := [(n, e)] } s with
        | .ok _ t => s := t
        | .stuck _ => unless (back ++ e.writes c.id ++ (e.calls w c.id).flatMap fun (p, f) => Explore.loopCells w p f).isEmpty do throw none
        | _ => throw (some c.id)
    | _ => throw (some c.id)
    there := c :: there
  return s

def setUp (w : World) : Option State := (deployAll_ w).toOption

/-- A contract whose deployment fails in the model. On the chain it may work at another height, or after some calls. -/
def notDeployed (w : World) : Option Principal := match deployAll_ w with | .error c => c | _ => none

/-- A contract that can never be deployed: every way fails, or it and another need each other. Then there is no state to say something
about, and every property would hold. -/
def cannotDeploy (w : World) : Option Principal :=
  (w.find? fun c => (below w c.id).any (fun p => p ≠ c.id && (below w p).contains c.id) ||
    let (ps, g) := (deployment w c).run { fuel := budget }; ps.isEmpty && !g.cut).map (·.id)

def asking : Ctx := let u := users.headD (.standard 0); ⟨u, u, u⟩

/-- With the sums for this state written into the functions that stand for them. -/
def Property.summed (q : Property) (w : World) (s : State) : World := q.sums.foldl (init := w) fun w x =>
  let all := (choices x s).map fun args => match callN w depth false ⟨asking.sender, asking.caller, x.self⟩ x.self x.called args s with | .ok (.uint n) _ => n | _ => 0
  let body : Expr := if all.sum ≤ maxUint then .lit (.uint all.sum) else .op .div [.lit (.uint 1), .lit (.uint 0)]
  w.map fun c => if c.id ≠ x.self then c else { c with fns := c.fns.map fun (n, f) => (n, if n = x.name then { f with body } else f) }

/-- Is it not true? If the model can't tell, such as when it asks a contract that isn't here, that doesn't count. -/
def Property.fails (q : Property) (w : World) (args : List Value) (s : State) : Bool :=
  match callN (q.summed w s) depth true asking q.self q.called args s with | .ok v _ => v != .bool true | .stuck _ => false | _ => true

/-- The start of a transaction. -/
def fresh_ (s : State) (height : Nat) : State :=
  { s with height, tenureHeight := height, burnHeight := 1000 + height, time := 1700000000 + 600 * height, moved := [], nftMoved := [], stxMoved := [], events := s.events.filter fun e => (noteOf e).isSome }

/-- Does it break the property in this state? An error breaks a test. An abort may come from what it calls, so it says nothing. -/
def Broken.shows (b : Broken) (w : World) (q : Property) (s : State) : Bool :=
  if !q.isTest then q.fails w b.args s else
    let w := match b.any with
      | none => w
      | some (f, args) => w.map fun c => if c.id ≠ q.self then c else { c with fns := c.fns.map fun (n, fd) =>
          (n, if n = "any-call" then { fd with body := .seq (.call f (args.map .lit)) (.lit (.bool true)) } else fd) }
    match callN w depth false ⟨b.sender, b.sender, q.self⟩ q.self q.called b.args (fresh_ s b.height) with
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

/-- Does it need this contract? -/
def Broken.uses (b : Broken) (p : Principal) : Bool :=
  b.calls.any (·.target = p) || (b.args ++ b.calls.flatMap (·.args) ++ (b.any.map (·.2)).getD []).any fun v => (parts_ v).any (· == .principal p)

/-- Can one of the calls come back to a function that is still running? The VM refuses that, and the model doesn't. -/
def Broken.returns (b : Broken) (w : World) (q : Property) : Bool :=
  let own := if q.isTest then q.called :: (b.any.map (·.1)).toList else []
  let run : List Fn := b.calls.map (fun c => (c.target, c.fn)) ++ own.map (q.self, ·)
  (reached w everyCall run []).any fun (p, f) => (w.find p f).any fun fd => (reached w everyCall (fd.body.calls w p) []).contains (p, f)

/-- The sums that a property uses, and the arguments that count for them, once it is broken. -/
def Broken.sums (b : Broken) (w : World) (q : Property) : List (Explore.Sum × List (List Value)) := Id.run do
  if q.sums.isEmpty then return []
  let w := noted w [q]
  let some s := (setUp w).bind fun s => b.calls.foldlM (fun s c => c.run w s) s | return []
  return q.sums.map fun x => (x, choices x s)

def search (w : World) (qs : List Property) (seed runs : Nat) : List (String × Broken) := Id.run do
  -- a sum that can't be followed is no sum
  let qs := qs.filter (·.noSum.isNone)
  let o := Pool.of w
  let w := noted w qs
  let some s0 := setUp w | return []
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
            return { calls, args, any, height := 11 + i, sender := ← pick (o.senders.filter (· matches .standard _)) } : R Broken).run g
          g := g'
          if b.shows w q s then
            found := (q.name, shorten w q s0 b) :: found
            break
  return found

/-! ## Aimed at one property

Short random runs rarely make the few calls that matter in the right order. So here each property gets a search of its own. It prefers the
functions that write what the property reads, then those that write what these read. It goes on from states that it has reached before, and
its values come from the contracts, the storage and the arguments that worked. -/

structure Aim where
  target : Principal
  fn : String
  params : List String
  types : List Shape
  /-- What it may read or change. -/
  cells : List Cell
  writes : List Cell
  /-- The numbers near those that it compares with. -/
  near : List Value
deriving Inhabited

def aimAt (w : World) (p : Principal) (n : String) (f : FnDef) : Aim :=
  let fns := (reached w everyCall [(p, n)] []).filterMap fun (p, n) => (w.find p n).map (p, ·)
  let near := (fns.flatMap fun (_, fd) => (literals fd.body).flatMap parts_).flatMap fun
    | .uint n => [Value.uint n, .uint (n + 1), .uint (n - 1)]
    | .int n => [Value.int n, .int (n + 1), .int (n - 1)]
    | v => [v]
  { target := p, fn := n, params := f.params, types := f.types, cells := (fns.flatMap fun (p, fd) => touches p fd.body).eraseDups,
    writes := (fns.flatMap fun (p, fd) => fd.body.writes p).eraseDups, near := near.eraseDups.filter fun | .uint n => n ≤ maxUint | _ => true }

/-- The functions by how directly they matter, with those that don't at the end. -/
def layers (cells : List Cell) (fns : List Aim) : List (List Aim) := Id.run do
  let mut cells := cells
  let mut rest := fns
  let mut out : List (List Aim) := []
  for _ in [0:3] do
    let (now, later) := rest.partition fun f => f.writes.any cells.contains
    if now.isEmpty then break
    out := out ++ [now]
    rest := later
    cells := (now.flatMap (·.cells) ++ cells).eraseDups
  return out ++ [rest]

/-- A state, and how to get there. -/
structure Spot where
  calls : List Call := []
  state : State
  used : List Value := []
  /-- The arguments with the names of their parameters, the last ones first. -/
  named : List (String × Value) := []
  height : Nat := 10

/-- What the variables hold that it reads. -/
def Aim.stored (f : Aim) (s : State) : List Value := f.cells.flatMap fun
  | .var p n => ((s.var p n).map parts_).getD []
  | _ => []

def Pool.aimed (o : Pool) (w : World) (f : Aim) (spot : Spot) (sender : Principal) (t : Shape) : R Value := do
  match t with
  | .trait id =>
    let some asked := (w.contract id.1).bind (·.decls.traits.lookup id.2) | o.value spot.used t
    let fit := w.filter fun c => c.id ≠ f.target && asked.all fun (n, _) => (w.fit id c.id n) matches .fits _ | .declared
    if fit.isEmpty then o.value spot.used t else return .principal (← pick fit).id
  | .principal => if ← chance 4 then return .principal sender else o.value spot.used t
  | .buff n => if ← chance 3 then return .buff (List.replicate n (← pick [0, 1, 2])) else o.value spot.used t
  | _ =>
    let known := if ← chance 2 then f.near else f.stored spot.state
    let known := known.filter t.holds
    if !known.isEmpty && (← chance 3) then pick known else o.value spot.used t

/-- Often the arguments that worked before, with one of them changed. -/
def Pool.args (o : Pool) (w : World) (f : Aim) (spot : Spot) (sender : Principal) (worked : Option (List Value)) : R (List Value) := do
  let new ← (f.params.zip f.types).mapM fun (n, t) => do
    -- what has the same name is often the same thing
    let same := (spot.named.filter fun (m, v) => m = n && t.holds v).map (·.2)
    if !same.isEmpty && (← chance 2) then pick (same.take 3) else o.aimed w f spot sender t
  match worked with
  | some old => if old.isEmpty || !(← chance 3) then return new else
      let i := (← pick (List.range (old.length + 1)))
      return if h : i < new.length then old.set i new[i] else old
  | none => return new

/-- Mostly the next block. But a deadline may have to pass, and the contracts name how long that takes. -/
def nextHeight (f : Aim) (h : Nat) : R Nat := do
  let waits := f.near.filterMap fun | .uint n => if 2 < n && n ≤ 5000 then some n else none | _ => none
  if !waits.isEmpty && (← chance 6) then return h + (← pick waits) else return h + 1

/-- Often somebody who has made a call already. -/
def Spot.sender (spot : Spot) (people : List Principal) : R Principal := do
  let again := (spot.calls.map (·.sender)).filter people.contains
  if again.isEmpty || !(← chance 2) then pick people else pick again

/-- `steps` calls to break `q`. -/
def aimed (w : World) (o : Pool) (s0 : State) (fns : List Aim) (q : Property) (seed steps : Nat) : Option Broken := Id.run do
  let me := aimAt w q.self q.called q.fn
  let order := layers (me.cells ++ q.sums.flatMap (·.cells)) fns
  let own := if q.isTest && (w.contract q.self).any anyCall && 0 < asks q.fn.body && !asksAs q.fn.body then fns.filter (·.target = q.self) else []
  let people := o.senders.filter (· matches .standard _)
  let mut g := mkStdGen seed
  let mut spots : Array Spot := #[{ state := s0 }]
  let mut seen : Std.HashSet (List (String × Nat)) := {}
  let mut worked : List ((Principal × String) × List Value) := []
  let mut last : Spot := { state := s0 }
  for i in [0:steps] do
    let mut spot := last
    if i ≠ 0 && !fns.isEmpty then
      let ((from_, f, c), g') := (do
        let from_ ← if (← chance 3) && last.calls.length < 14 then pure last else
          let n := spots.size
          let k ← if ← chance 2 then pick (List.range (min n 12)) else pick (List.range n)
          pure (spots.getD (n - 1 - k) last)
        -- as long as none that matters directly works, what they need comes first
        let direct := order.headD []
        let layer ← if (direct.any fun f => (worked.lookup (f.target, f.fn)).isSome) && (← chance 2) then pure direct else pick order
        let f ← pick (if layer.isEmpty then fns else layer)
        -- one that never worked may be what is missing
        let f ← if (worked.lookup (f.target, f.fn)).isSome && (← chance 3) then
            let open_ := (order.dropLast.flatten).filter fun f => (worked.lookup (f.target, f.fn)).isNone
            if open_.isEmpty then pure f else pick open_
          else pure f
        let sender ← from_.sender o.senders
        let args ← o.args w f from_ sender (worked.lookup (f.target, f.fn))
        return (from_, f, { target := f.target, fn := f.fn, args, sender, height := ← nextHeight f from_.height }) : R (Spot × Aim × Call)).run g
      g := g'
      let some t := c.run w from_.state | continue
      spot := { calls := from_.calls ++ [c], state := t, used := (.principal c.sender :: c.args.flatMap parts_ ++ from_.used).take 40, named := (f.params.zip c.args ++ from_.named).take 40, height := c.height }
      worked := ((f.target, f.fn), c.args) :: worked.filter (·.1 ≠ (f.target, f.fn))
      -- a state is worth keeping if these functions haven't been called this often yet
      let names := (spot.calls.map (·.fn)).mergeSort (· ≤ ·)
      let key := names.eraseDups.map fun n => (n, min 3 (names.count n))
      if !seen.contains key || i % 10 = 0 then
        seen := seen.insert key
        spots := if spots.size < 600 then spots.push spot else (spots.eraseIdxIfInBounds (1 + i % 300)).push spot
      last := spot
    for _ in [0:if q.isTest then 6 else if q.fn.types.isEmpty then 1 else 4] do
      let (b, g') := (do
        let sender ← spot.sender people
        let args ← o.args w me spot sender none
        if !q.isTest then return { calls := spot.calls, args, height := spot.height + 1 }
        let any ← if own.isEmpty then pure none else do
          let f ← pick own
          pure (some (f.fn, ← o.args w f { spot with used := args.flatMap parts_ ++ spot.used, named := me.params.zip args ++ spot.named } sender (worked.lookup (f.target, f.fn))))
        return { calls := spot.calls, args, any, sender, height := ← nextHeight me spot.height } : R Broken).run g
      g := g'
      if b.shows w q spot.state then return some (shorten w q s0 b)
  return none

/-- The same for each of them, a few times with other seeds, and as many at once as there are cores. Another round only starts within
`limit` milliseconds. -/
def searchEach (w : World) (qs : List Property) (rounds steps limit : Nat) : IO (List (String × Broken)) := do
  let o := Pool.of w
  let w := noted w qs
  let some s0 := setUp w | return []
  let fns := w.flatMap fun c => c.fns.filterMap fun (n, f) => if f.kind = .pub then some (aimAt w c.id n f) else none
  let start ← IO.monoMsNow
  let mut left := qs.filter (·.noSum.isNone)
  let mut found : List (String × Broken) := []
  for r in [0:rounds] do
    if left.isEmpty || (0 < r && start + limit < (← IO.monoMsNow)) then break
    let tasks := left.map fun q => (q, Task.spawn fun _ => aimed w o s0 fns q (7 + r) steps)
    let ended := tasks.map fun (q, t) => (q, t.get)
    found := found ++ ended.filterMap fun (q, b) => b.map (q.name, ·)
    left := ended.filterMap fun (q, b) => if b.isNone then some q else none
  return found

end Clarity.Prove
