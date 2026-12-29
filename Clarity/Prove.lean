import Clarity.Explore

/-!
# Properties written in Clarity

A property is a read-only function whose name starts with `invariant-`. It must return `true` for all arguments, after deployment and after
any calls by anyone. `prove` tries to show that, by induction:

- it holds once the contract is deployed;
- it still holds when time passes;
- if all properties hold, then they do after each public function of each contract here, whatever its arguments, called by any account or
  contract that isn't one of these;
- the same for a round of each loop that isn't followed, and for each call that is a `Step` of its own.

A call to a contract that isn't here may call any public function of those that are. So if the properties hold when it starts, they hold
when it returns; otherwise nothing is known then. If one of these contracts makes the call as itself, all of that has to be so for this
contract as the sender, too.

Properties that can't be shown are dropped, and the rest is tried again without them.

Like `Clarity.Explore`, on which it relies, this is a program that isn't proven. It takes the same things for granted.
-/
namespace Clarity.Prove
open Clarity Explore

/-! ## Rewriting terms -/

def rebuild (t : T) (as : List T) : T := match t.head, as with
  | .op o, as => opT o as
  | .ite, [c, a, b] => iteT c a b
  | .and, as => andT as
  | .or, as => orT as
  | .inner, [a] => innerT a
  | .innerErr, [a] => innerErrT a
  | .tuple ns, as => tupleT (ns.zip as)
  | h, as => app h as t.type

partial def subst (f : T → Option T) (t : T) : T := match f t with
  | some u => u
  | none => if t.args.isEmpty then t else
    let as := t.args.map (subst f)
    if (as.zip t.args).all fun (a, b) => a == b then t else rebuild t as

partial def subterms (t : T) (seen : List T := []) : List T :=
  if seen.contains t then seen else t.args.foldl (fun l a => subterms a l) (t :: seen)

/-- Those that are worked out whenever `t` is: not the sides of an `if`, nor what may not be reached in an `and` or `or`. Only these tell
anything: `(- a b)` says that `a` is at least `b`, but not in a side that isn't taken. -/
partial def evaluated (t : T) (seen : List T := []) : List T :=
  if seen.contains t then seen else
    (match t.head with | .ite | .and | .or => t.args.take 1 | _ => t.args).foldl (fun l a => evaluated a l) (t :: seen)

/-- Is there such a value, if those in `known` are worked out? An argument or what storage holds always is one, but `(- a b)` may not be. -/
partial def exists_ (known : List T) (t : T) : Bool :=
  known.contains t || (t.head matches .lit _ | .input _ | .read .. | .tuple _ | .sum ..) && t.args.all (exists_ known)

partial def contains (t u : T) : Bool := t == u || u.size < t.size && t.args.any (contains · u)

/-! ## Can these facts all hold? -/

abbrev Lit := T × Bool

partial def flat (l : Lit) : List Lit := match l.1.head, l.1.args, l.2 with
  | .op .not, [a], b => flat (a, !b)
  | .and, ts, true => ts.flatMap fun t => flat (t, true)
  | .or, ts, false => ts.flatMap fun t => flat (t, false)
  | _, _, _ => [l]

/-- What a fact lets us replace elsewhere. -/
def rules (l : Lit) : List (T × T) := match l.1.head, l.1.args, l.2 with
  | .op .isEq, [a, b], true =>
    if a.val.isSome then [(b, a)] else if b.val.isSome then [(a, b)] else
    if a.size < b.size then (if contains b a then [(l.1, yes)] else [(b, a)]) else if contains a b then [(l.1, yes)] else [(a, b)]
  | .op .isSome, [m], true => [(l.1, yes), (m, opT .mkSome [innerT m])]
  | .op .isSome, [m], false => [(l.1, no), (m, lit .none)]
  | .op .isOk, [m], true => [(l.1, yes), (m, opT .mkOk [innerT m])]
  | .op .isOk, [m], false => [(l.1, no), (m, opT .mkErr [innerErrT m])]
  | _, _, b => [(l.1, lit (.bool b))]

def rewrite (rs : List (T × T)) (t : T) : T := Id.run do
  let mut t := t
  for _ in [0:4] do
    let u := subst (fun x => (rs.find? (·.1 == x)).map (·.2)) t
    if u == t then break
    t := u
  return t

/-- The facts with everything replaced that they say, or `none` if two of them exclude each other. -/
def saturate (facts : List Lit) (fuel : Nat := 600) : Option (List Lit) := Id.run do
  let mut todo := facts
  let mut done : List Lit := []
  let mut rs : List (T × T) := []
  for _ in [0:fuel] do
    match todo with
    | [] => return some done
    | (t, b) :: rest =>
      todo := rest
      let u := rewrite rs t
      if let some v := u.val then
        if v == .bool b then continue else return none
      match flat (u, b) with
      | [l] =>
        if l.1.val.isSome then todo := l :: todo; continue
        let new := rules l
        let mut kept := []
        for d in done do
          let e := rewrite new d.1
          if e == d.1 then kept := kept ++ [d] else todo := (e, d.2) :: todo
        done := kept ++ [l]
        -- the older ones may have what is replaced now
        rs := new ++ rs.map fun (a, c) => (a, rewrite new c)
      | ls => todo := ls ++ todo
  return some (done ++ todo)

/-- The most that a sum can be, if its parts are at most `up`. -/
def topOf (up : List (T × Int)) (l : Lin) : Option Int := l.terms.foldl (init := some l.const) fun n (u, d) => do
  let n ← n
  if 0 < d then return n + d * (← up.lookup u) else if u.type = some .uint then return n else none

/-- The most that each number can be, going by the facts and by the most that others can be. -/
def tops (ls : List Lin) : List (T × Int) := Id.run do
  let mut out : List (T × Int) := []
  for _ in [0:5] do
    let before := out
    for l in ls do for (t, c) in l.terms do if c < 0 then
      if let some n := topOf out { l with terms := l.terms.filter (!·.1 == t) } then
        let n := n.fdiv (-c)
        if (out.lookup t).all (n < ·) then out := (t, n) :: out.filter (!·.1 == t)
    if out == before then break
  return out

/-- No accounts have more of a token together than there is. -/
def balanceLimits (done : List Lit) (terms : List T) : List Lin := Id.run do
  let mut out : List Lin := []
  let balances := terms.filter fun t => match t.head with | .read _ (.ftBalance _) _ => true | _ => false
  let apart (a b : T) : Bool := match (eqT a b).val with
    | some (.bool false) => true
    | _ => done.any fun (t, v) => !v && t == eqT a b
  let mut seen : List Head := []
  for b in balances do
    if seen.contains b.head then continue
    seen := b.head :: seen
    if let .read p (.ftBalance t) n := b.head then
      let mine := balances.filter (·.head = b.head)
      let supply := app (.read p (.ftSupply t) n) [] (some .uint)
      -- each with all those that are known to be others
      for m in mine do
        let group := mine.foldl (init := [m]) fun g x => if g.all fun y => match x.args, y.args with | [a], [c] => apart a c | _, _ => false then g ++ [x] else g
        out := { terms := (supply, 1) :: group.map (·, -1) } :: out
  return out

/-- Those of `ls` that have to do with `l`, the closest first. -/
def near (l : Lin) (ls : List Lin) : List Lin := Id.run do
  let mut out : List Lin := []
  let mut left := ls
  for _ in [0:4] do
    let atoms := (l :: out).flatMap (·.terms.map (·.1))
    let (new, far) := left.partition fun m => m.terms.any fun (t, _) => atoms.contains t
    out := out ++ new
    left := far
    if 40 < out.length then break
  return out.take 60

/-- What holds of products, and of quotients by the same number. All of these are of whole numbers from 0 up, and `terms` are `evaluated`. -/
def limits (terms : List T) (known : List Lin) : List Lin := Id.run do
  let mut out : List Lin := []
  let mut up := tops known
  -- can a > b not be?
  let atMost (known : List Lin) (a b : T) : Bool := a == b ||
    let more := (linear b).add (linear a) (-1)
    refuted ((Lin.add { const := -1 } more (-1)) :: near more known ++ (more.terms.flatMap fun x => bounds x.1))
  let two (o : Op) := terms.filterMap fun t => if t.head = .op o && t.type = some .uint then match t.args with | [a, b] => some (t, a, b) | _ => none else none
  let quotients := two .div
  for (q, a, c) in quotients do for (r, b, d) in quotients do
    if q != r && c == d && c.val.isNone && atMost known a b then out := { terms := [(r, 1), (q, -1)] } :: out
  -- `n` is below `d` times one more than the most that `n / d` can be
  for (q, n, d) in quotients do if d.val.isNone then if let some k := topOf up { terms := [(q, 1)] } then if 0 ≤ k then
    out := (Lin.add {} (linear d) (k + 1)).add ((linear n).add { const := 1 }) (-1) :: out
  -- if `n / d` is below `p`, then `n` is below `d * p`. With `p` a price `a / s`, that is what so many shares `s` or `b / p` are worth at most
  for (p, a, s) in quotients do for (q, n, d) in quotients do
    let below := known.any fun l => l.const < 0 && l.terms.length = 2 && l.terms.any fun (t, k) => 0 < k && t == p && l.terms.any fun (u, j) => j = -k && u == q
    if p == q || !below then continue
    let shares := linear d
    let worth := shares.terms.foldl (init := some (Lin.add {} { terms := [(p, 1)] } shares.const)) fun w (u, k) => do
      let w ← w
      -- what is taken off has to be exact
      if k < 0 then return w.add (linear (opT .mul [u, p])) k
      if u == s then return w.add (linear a) k
      match u.head, u.args with
      | .op .div, [b, r] => if u.type = some .uint && r == p then return w.add (linear b) k else none
      | _, _ => none
    if let some w := worth then if 0 ≤ shares.const then out := (w.add (linear n) (-1)).add { const := 1 } (-1) :: out
  -- the inner ones first
  let products := ((two .mul).filter fun (_, a, b) => a.val.isNone && b.val.isNone).mergeSort fun x y => x.1.size ≤ y.1.size
  for (t, a, b) in products do
    if let (some x, some y) := (topOf up (linear a), topOf up (linear b)) then if 0 ≤ x && 0 ≤ y then
      out := { terms := [(t, -1)], const := x * y } :: out
      if (up.lookup t).all (x * y < ·) then up := (t, x * y) :: up
    -- `x * (y / z)` is at most `y` if `x` is at most `z`
    for (x, q) in [(a, b), (b, a)] do if q.head = .op .div then if let [y, z] := q.args then
      if atMost (out ++ known) x z then out := (linear y).add { terms := [(t, 1)] } (-1) :: out
    for (u, c, d) in products do
      if t == u then continue
      let others : Option (T × T) := if a == c then some (b, d) else if a == d then some (b, c) else if b == c then some (a, d) else if b == d then some (a, c) else none
      if let some (x, y) := others then if atMost (out ++ known) x y then out := { terms := [(u, 1), (t, -1)] } :: out
  return out

/-- Every bit of arithmetic in the facts, held against itself. -/
def numbersClash (done : List Lit) : Bool := Id.run do
  let terms := done.foldl (fun l d => subterms d.1 l) []
  let mut ls := done.flatMap fun (t, v) => match t.head, t.args, v with
    | .op .isEq, [a, b], false =>
      let atMost (a b : T) := done.any fun (u, v) => v && u == opT .le [a, b] || !v && u == opT .lt [b, a]
      let below (a b : T) : Lin := ((linear b).add (linear a) (-1)).add { const := 1 } (-1)
      if a.type = some .uint && b.val == some (.uint 0) then [(linear a).add { const := 1 } (-1)] else
      if !isNumber a then [] else (if atMost a b then [below a b] else []) ++ if atMost b a then [below b a] else []
    | _, _, _ => constraint t v
  ls := ls ++ balanceLimits done terms
  let mut atoms : List T := []
  -- `limits` can bring new ones
  for more in [true, false] do
    for _ in [0:4] do
      let new := (ls.flatMap (·.terms.map (·.1))).foldl (init := ([] : List T)) fun l t => if atoms.contains t || l.contains t then l else t :: l
      if new.isEmpty then break
      atoms := atoms ++ new
      ls := ls ++ new.flatMap bounds
    if more then ls := ls ++ limits (done.foldl (fun l d => evaluated d.1 l) []) ls
  let up := tops ls
  if ls.any fun l => (topOf up l).any (· < 0) then return true
  -- what shares no number has nothing to do with each other
  let mut left := ls
  for _ in [0:ls.length] do
    match left with
    | [] => break
    | l :: rest =>
      let mut part := [l]
      left := rest
      for _ in [0:12] do
        let (near, far) := left.partition fun m => m.terms.any fun (t, _) => part.any fun p => p.terms.any (·.1 == t)
        if near.isEmpty then break
        part := part ++ near
        left := far
      if refuted part 16 then return true
  return false

/-- Something to look at both ways. -/
def choice (done : List Lit) : Option T := Id.run do
  let first (t : T) : T := Id.run do
    let mut t := t
    for _ in [0:8] do match t.head, t.args with
      | .and, a :: _ | .or, a :: _ | .op .not, [a] => t := a
      | _, _ => break
    return t
  let terms := done.foldl (fun l d => evaluated d.1 l) []
  let known (t : T) : Bool := done.any (·.1 == t)
  -- the smallest first, since there can be one in the condition of another
  let conditions := (terms.filterMap fun t => if t.head = .ite then t.args.head?.map first else none).filter (!known ·)
  if let c :: cs := conditions then return some (cs.foldl (fun a b => if b.size < a.size then b else a) c)
  let mut best : Option T := none
  for (t, v) in done do match t.head, v with
    | .or, true | .and, false => if (best.map (·.args.length)).all (t.args.length < ·) then best := some t
    | _, _ => pure ()
  if let some b := best then if let some a := b.args.find? (fun a => !known (first a)) then return some (first a)
  -- the value may be there or not
  for t in terms do if t.head = .op .defaultTo then if let [_, a] := t.args then
    let c := isSomeT a
    if c.val.isNone && !known (first c) then return some (first c)
  -- a truth value that is compared, or numbers that differ
  for (t, v) in done do match t.head, t.args, v with
    | .op .isEq, [a, b], _ => if a.type = some .bool then
        if let some c := [a, b].find? fun c => c.val.isNone && !known (first c) then return some (first c)
    | _, _, _ => pure ()
  for (t, v) in done do match t.head, t.args, v with
    | .op .isEq, [a, b], false => if isNumber a && b.val != some (.uint 0) then
        let c := opT .lt [a, b]
        if !known c && !known (opT .lt [b, a]) && c.val.isNone then return some c
    | _, _, _ => pure ()
  let balances := terms.filter fun t => match t.head with | .read _ (.ftBalance _) _ => true | _ => false
  for a in balances do for b in balances do
    if a != b && a.head = b.head then match a.args, b.args with
      | [x], [y] => let e := eqT x y; if e.val.isNone && !known e then return some e
      | _, _ => pure ()
  return none

/-- `none` if the facts can't all hold, and otherwise some that may, as far as this can tell. The state counts what may still be tried. -/
partial def model (facts : List Lit) : StateM Nat (Option (List Lit)) := do
  let some done := saturate facts | return none
  if numbersClash done then return none
  if (← get) = 0 then return some done
  modify (· - 1)
  let some c := choice done | return some done
  match ← model ((c, true) :: done) with
  | some m => return some m
  | none => model ((c, false) :: done)

/-! ## Properties -/

/-- A read-only function `invariant-…` that must always be true, or a private function `test-…` that must not return an error. -/
structure Property where
  self : Principal
  called : String
  fn : FnDef
  /-- No other property has it. -/
  name : String := called
  /-- What the `sum-of-` functions stand for that it may call. -/
  sums : List Sum := []
  /-- Why one of them can't stand for a sum. -/
  noSum : Option String := none
  /-- It is so in any state, even if a sum is larger than a number can be. -/
  law : Bool := false

def Property.isTest (q : Property) : Bool := q.fn.kind = .priv

/-! ## Sums -/

/-- For following one function. -/
def budget : Nat := 100000

/-- `sum-of-f` has no arguments and is just `u0`, which it would be for the VM. Then it stands for the sum of `f` over all arguments. -/
def isSum (n : String) (f : FnDef) : Bool := n.startsWith "sum-of-" && f.kind != .pub && f.params.isEmpty && f.body matches .lit (.uint 0)

def summedBy (name : String) : String := (name.drop "sum-of-".length).toString

/-- Is this meant to be a sum? One that is written differently is refused, since it would be taken for what the source says. -/
def likeSum (w : World) (p : Principal) (n : String) : Bool :=
  n.startsWith "sum-of-" && (w.find p n).any fun f => isSum n f || f.params.isEmpty && (w.find p (summedBy n)).isSome

/-- What `sum-of-f` stands for. This makes sure that it is a sum of finitely many entries, and that each write changes only one of them. -/
def Sum.of (w : World) (p : Principal) (name : String) : Except String Sum := do
  let called := summedBy name
  unless (w.find p name).any (isSum name) do throw s!"{name} has to be exactly (define-private ({name}) u0)"
  let some fd := w.find p called | throw s!"{name} needs a function {called}"
  if fd.kind = .pub || fd.params.isEmpty then throw s!"{called} has to be a read-only or private function with at least one argument"
  let unknowns := (fd.params.zip fd.types).map fun (n, t) => app (.input s!"{name} {n}") [] (some (match t with | .trait _ => .principal | t => t))
  let run (log : List Entry) := (Explore.run { w, self := p, sender, caller, env := fd.params.zip unknowns } fd.body { store := { log } }).run { fuel := budget }
  let (ends, g) := run []
  if (reached w everyCall [(p, called)] []).any fun (q, n) => likeSum w q n then throw s!"{called} may not use a sum itself"
  if ends.any (!·.1.store.log.isEmpty) then throw s!"{called} may not change anything"
  if g.cut || !g.gaps.isEmpty || !g.steps.isEmpty || !g.long.isEmpty then throw s!"{called} can't be followed"
  if ends.any (·.2 matches .abort _) then throw s!"{called} may abort"
  let values := ends.filterMap fun | (_, .val t) | (_, .ret t) => some t | _ => none
  if values.any (·.type != some .uint) then throw s!"{called} has to return an unsigned number"
  let terms := (ends.flatMap (·.1.facts.map (·.t)) ++ values).foldl (fun l t => subterms t l) []
  let mut keys : List (Cell × T) := []
  for t in terms do match t.head, t.args with
    | .read q (.mapGet m _) 0, [k] =>
      if q ≠ p then throw s!"{called} may only read maps of its own contract"
      unless keys.any (fun x => x.1 = .map q m && x.2 == k) do keys := keys ++ [(.map q m, k)]
    | .read .., _ => throw s!"{called} may only read maps"
    | .input _, _ => unless unknowns.contains t do throw s!"{called} may not depend on who calls it"
    | .op o, _ => if fromChain o then throw s!"{called} may not depend on the block"
    | .lit _, _ | .tuple _, _ | .inner, _ | .innerErr, _ | .ite, _ | .and, _ | .or, _ | .fails _, _ => pure ()
    | _, _ => throw s!"{called} can't be followed"
  let s : Sum := { self := p, name, called, fn := fd, unknowns, keys }
  for (c, k) in keys do
    let some mine := s.touched c k | throw s!"{called} has to use all its arguments, as they are, in the key of each map"
    -- another key of the same map must belong to the same arguments, and every key to some
    let any := app (.input "any entry") [] (match w.contract p, c with | some c', .map _ m => ((c'.decls.maps.find? (·.1 = m)).map (·.2.1)) | _, _ => none)
    if !(mine.zip unknowns).all (fun (a, b) => a == b) then throw s!"{called} may read a map only for one key"
    if ((s.touched c any).getD []).map (·.type) != fd.types.map some then throw s!"the arguments of {called} need the same types as in the key of each map"
  -- without entries there must be nothing to add up
  if (run [.start p]).1.any fun | (_, .val t) | (_, .ret t) => t.val != some (.uint 0) | _ => true then throw s!"{called} has to be u0 where there is no entry"
  return s

/-- The sums that a function may ask for. -/
def sumsIn (w : World) (p : Principal) (f : String) : List (Except String Sum) :=
  (reached w everyCall [(p, f)] []).filterMap fun (q, n) =>
    if likeSum w q n then some (Sum.of w q n) else none

/-- Does this code ask for a sum? -/
def asksSum (w : World) (p : Principal) (e : Expr) : Bool := (reached w everyCall (e.calls w p) []).any fun (q, n) => (w.find q n).any (isSum n)

def properties (w : World) : List Property :=
  -- most projects have none
  let sums (p : Principal) (f : String) := if w.any fun c => c.fns.any fun (n, _) => n.startsWith "sum-of-" then sumsIn w p f else []
  let all : List Property := w.flatMap fun c => c.fns.filterMap fun (n, f) =>
    if n.startsWith "invariant-" && f.kind = .readOnly || n.startsWith "test-" && f.kind = .priv then
      let found := sums c.id n
      some { self := c.id, called := n, fn := f, sums := found.filterMap (·.toOption), noSum := found.findSome? fun | .error e => some e | .ok _ => none }
    else none
  all.map fun q => if (all.filter (·.called = q.called)).length ≤ 1 then q else
    let short : Principal → String | .contract _ c => c | p => p.text
    let clash := all.any fun r => r.called = q.called && r.self ≠ q.self && short r.self = short q.self
    { q with name := s!"{if clash then q.self.text else short q.self}.{q.called}" }

/-! ## Which contracts are there -/

def children : Expr → List Expr
  | .lit _ | .var _ => []
  | .ret e | .tryE e | .filter _ e | .asSelf e => [e]
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => [a, b]
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => [a, b, c]
  | .op _ es | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => es
  | .asContract _ es b => es ++ [b]
  | .restrict o _ es b => o :: es ++ [b]

/-- The contracts that an expression calls by name, itself or through functions of its own contract `c`. It can't run before they are
deployed. -/
def named (c : Contract) (es : List Expr) : List Principal := Id.run do
  let rec parts : Nat → Expr → List Expr | 0, e => [e] | n + 1, e => e :: (children e).flatMap (parts n)
  let mut out : List Principal := []
  let mut done : List String := []
  let mut todo := es
  for _ in [0:c.fns.length + 1] do
    let all := todo.flatMap (parts 1000)
    out := out ++ all.filterMap fun | .callContract p .. => some p | _ => none
    let fns := (all.filterMap fun | .call f _ | .fold f .. | .map f _ | .filter f _ => some f | _ => none).eraseDups.filter (!done.contains ·)
    done := done ++ fns
    todo := fns.filterMap fun f => (lookup c.fns f).map (·.body)
  return out.eraseDups

/-- This contract and those that must have been deployed before it, for what it runs then and for its public functions. What only its
properties call doesn't count, since these aren't deployed. -/
def below (w : World) (p : Principal) : List Principal := Id.run do
  let mut out := [p]
  let mut todo := [p]
  for _ in [0:w.length + 1] do
    todo := ((todo.filterMap w.contract).flatMap fun c => named c (c.init.map (·.2) ++ (c.fns.filter (·.2.kind = .pub)).map (·.2.body))).eraseDups.filter fun q =>
      (w.contract q).isSome && !out.contains q
    out := out ++ todo
  return out

/-- The contracts that have to be there for the property to mean anything. -/
def Property.needs (q : Property) (w : World) : List Principal :=
  let called := ((w.contract q.self).map fun c => named c [q.fn.body]).getD []
  (below w q.self ++ (called.filter fun p => (w.contract p).isSome).flatMap (below w)).eraseDups

/-- Its arguments, and who asks. -/
def Property.unknowns (q : Property) : List T := (q.fn.params.zip q.fn.types).map fun (n, t) =>
  app (.input s!"{q.name} {n}") [] (some (match t with | .trait _ => .principal | t => t))
def asker (n : String) : T := app (.input s!"whoever asks for {n}") [] (some .principal)

/-- Run it on the storage that `p` leaves. -/
def Property.run (q : Property) (w : World) (args : List T) (p : Path) : M Ends := do
  let who := asker q.name
  let rs ← Explore.run { w, self := q.self, sender := who, caller := who, sums := q.sums, fits := !q.law, env := q.fn.params.zip args } q.fn.body p
  return rs.map fun (p, e) => (p, match e with | .ret t => .val t | e => e)

/-- That it is true, as one condition. Nothing if that isn't known. -/
def Property.formula (q : Property) (w : World) (args : List T) (log : List Entry) : M (Option T) := do
  let g ← get
  set { g with cut := false }
  let rs ← q.run w args { store := { log } }
  let cut := (← get).cut
  modify ({ · with cut := g.cut })
  if cut then return none
  return some <| orT <| rs.filterMap fun (p, e) => match e with
    | .val t => some (andT ((p.facts.reverse.map fun f => if f.holds then f.t else notT f.t) ++ [t]))
    | _ => none

/-- Where the arguments of a property have to be `key`, for the read `pattern` in it to be the read of `key`. -/
partial def matches_ (unknowns : List T) (pattern key : T) (found : List (T × T)) : Option (List (T × T)) :=
  if unknowns.contains pattern then
    match found.find? (·.1 == pattern) with
    | some (_, k) => if k == key then some found else none
    | none => some (found ++ [(pattern, key)])
  else if pattern == key then some found else
  match pattern.fields?, key.fields? with
  | some fs, some gs => if fs.length ≠ gs.length then none else (fs.zip gs).foldlM (fun l (f, g) => matches_ unknowns f.2 g.2 l) found
  | some fs, none => fs.foldlM (fun l f => matches_ unknowns f.2 (getT f.1 key) l) found
  | _, _ => none

def cellOf (p : Principal) : Op → Option Cell
  | .varGet n => some (.var p n) | .mapGet n _ => some (.map p n) | .ftBalance t => some (.ft p t) | .ftSupply t => some (.supply p t)
  | .nftOwner t _ => some (.nft p t) | .stxBalance => some .stx | _ => none
/-- What an expression may read or change itself. -/
partial def touches (p : Principal) (e : Expr) : List Cell :=
  (match e with
    | .op o _ => o.writes p ++ (if o matches .stxAccount | .stxSupply then [.stx] else (cellOf p o).toList)
    | _ => []) ++ (children e).flatMap (touches p)

def readOf (t : T) : Option (Cell × Option T) := match t.head with
  | .read p o _ => (cellOf p o).map fun c => (c, t.args.head?)
  | _ => none
/-- What this very term reads. -/
def readCells (t : T) : List Cell := match t.head with
  | .sum _ _ cs _ => cs
  | _ => (readOf t).toList.map (·.1)

/-- What a property says without any call before it, with its reads. -/
structure Known where
  q : Property
  reads : List (Cell × T)
  cells : List Cell
  /-- `Property.needs` -/
  needs : List Principal
  /-- Only a guess, which most often is wrong. The proof of another property doesn't look at it. -/
  guess : Bool := false
  /-- It is about any two choices of the same arguments. -/
  pairs : Bool := false

/-- Something that has to keep the properties, too: a function, and for whom it runs. -/
structure Part where
  self : Principal
  fn : String
  sender : T
  caller : T
  /-- The contract that is being deployed meanwhile. Nothing holds yet that needs it. -/
  during : Option Principal := none
deriving BEq

structure Setting where
  w : World
  /-- Those that are taken to hold before. -/
  known : List Known
  /-- The public functions that may matter to them, as anyone calls them. -/
  entries : List Part := []
  /-- `Prove.below` for each contract. -/
  under : List (Principal × List Principal)
  /-- What is always so of the sums that the properties use. -/
  laws : List Known := []

def Setting.below (s : Setting) (p : Principal) : List Principal := (s.under.lookup p).getD []

/-- The arguments for which a property may have to do with these reads. -/
def Known.instances (k : Known) (reads : List (Cell × T)) : List (List T) := Id.run do
  let us := k.q.unknowns
  let mut out := [us]
  for (c, pattern) in k.reads do
    for (d, key) in reads do
      if c = d then if let some found := matches_ us pattern key [] then
        let args := us.map fun u => ((found.find? (·.1 == u)).map (·.2)).getD u
        unless out.any (· == args) do out := out ++ [args]
  -- a law about just any entry says nothing, and only hides what is missing
  if k.pairs then
    let one := (out.map (·.take (us.length / 2))).filter (·.all (!us.contains ·))
    return (one.zipIdx.flatMap fun (a, i) => (one.drop (i + 1)).map (a ++ ·)).take 10
  return if k.q.law then out.filter (·.all (!us.contains ·)) |>.take 16 else out.take 16

def Lit.ofFact (f : Fact) : Lit := (f.t, f.holds)

/-- Can these `facts` hold for `q` after `log`, given that all properties do on the storage in `before`? Then, what may be the case.
The contracts in `there` are deployed, and so are those that `q` needs. A property that needs another one may not hold yet. -/
def possible (s : Setting) (there : List Principal) (q : Property) (facts : List Lit) (log : List Entry) (before : List (List Entry)) (alter : T → T := id) : M (Option (List Lit)) := do
  let terms := facts.foldl (fun l f => subterms f.1 l) []
  let written := log.filterMap fun | .set c (some k) _ => some (c, k) | _ => none
  -- only the properties that have to do with it, by the storage they read, or with one that has
  let mut cells := (terms.flatMap readCells).eraseDups
  let mut related : List Known := []
  let there := there ++ ((s.known.find? (·.q.name = q.name)).map (·.needs)).getD []
  let usable := s.laws ++ s.known.filter fun k => k.needs.all there.contains && (!k.guess || k.q.name = q.name)
  for _ in usable do
    let new := usable.filter fun k => k.cells.any cells.contains && related.all (·.q.name ≠ k.q.name)
    if new.isEmpty then break
    related := related ++ new
    cells := (cells ++ new.flatMap (·.cells)).eraseDups
  let effort := if (s.known.find? (·.q.name = q.name)).any (·.guess) then 300 else 1500
  -- often what it says of the storage before is enough, and fewer facts are quicker to look through
  let mut answer : Option (List Lit) := some []
  for group in [related.filter (·.q.name = q.name), related] do
    let mut said : List T := []
    let mut around := terms
    let mut known := facts.foldl (fun l f => evaluated f.1 l) []
    let mut used : List (String × List T × Nat) := []
    -- what a property says may be about something new
    for _ in [0:2] do
      let reads := ((around.filterMap readOf).filterMap fun (c, k) => k.map (c, ·)).filter (exists_ known ·.2) ++ written
      for k in group do for args in k.instances reads do for (old, i) in before.zipIdx do
        if used.any fun u => u.1 = k.q.name && u.2.2 = i && u.2.1 == args then continue
        used := (k.q.name, args, i) :: used
        if let some t ← k.q.formula s.w args old then
          let t := alter t
          said := said ++ [t]
          around := subterms t around
          known := evaluated t known
    answer := ((model (facts ++ said.map (·, true))).run effort).1
    if answer.isNone then break
  -- what is said of the arguments of other properties explains nothing
  if let some m := answer then
    let others := (s.laws ++ s.known).flatMap fun k => if k.q.name = q.name then [] else asker k.q.name :: k.q.unknowns
    return some (m.filter fun (t, _) => !others.any (contains t ·))
  return none

/-- Does the property hold on the storage that `p` leaves, given that all do on those in `before`? Otherwise, what may be the case. -/
def holds (s : Setting) (there : List Principal) (q : Property) (p : Path) (before : List (List Entry)) (alter : T → T := id) (more : List Lit := []) : M (Option (List Lit)) := do
  let gaps := (← get).gaps.length
  modify ({ · with fuel := budget })
  let rs ← q.run s.w q.unknowns p
  if (← get).cut || gaps < (← get).gaps.length then return some [(app (.unknown 0 s!"the property isn't followed: {(← get).cut} {(← get).gaps.drop gaps}") [], true)]
  for (r, e) in rs do
    if p.steps.length < r.steps.length then return some [(app (.unknown 0 "a loop in the property") [], true)]
    let wrong : List Lit := match e with | .val t => [(t, false)] | _ => []
    if let some m ← possible s there q (r.facts.map Lit.ofFact ++ wrong ++ more) p.store.log before alter then return some m
  return none

/-! ## Steps on the way -/

/-- Others from outside, who call while a contract that isn't here runs. -/
def sender' : T := app (.input "another sender") [] (some .principal)
def caller' : T := app (.input "another caller") [] (some .principal)

def isOurs (w : World) (t : T) : Bool := match t.val with
  | some (.principal p) => (w.contract p).isSome
  | _ => ![sender, caller, sender', caller'].contains t

/-- What may run in this step. `none` if it isn't known for whom. -/
def Step.runs (s : Setting) (step : Step) (during : Option Principal) : Option (List Part) :=
  let part := step.part.map fun (q, f) => (⟨q, f, step.sender, if q = step.self then step.caller else lit (.principal step.self), during⟩ : Part)
  -- a contract that isn't here can call back, for whom it was called
  let own := part.isNone && isOurs s.w step.sender
  if own && step.sender.val.isNone then none else
  -- or it is one of these, and is called by this contract
  let called := if part.isSome then [] else (step.expr.calls s.w step.self).filterMap fun (q, f) =>
    if q ≠ step.self && (s.w.find q f).any (·.kind = .pub) then some (⟨q, f, step.sender, lit (.principal step.self), during⟩ : Part) else none
  some (part.toList ++ called ++ if own then s.entries.map ({ · with sender := step.sender, during }) else [])

/-- The storage at which all properties hold on this path, the start first, and what that relies on. Then those that don't hold when a call
starts. -/
def settled (s : Setting) (there : List Principal) (during : Option Principal) (p : Path) (start : List (List Entry)) : M (List (List Entry) × List Part × List (Property × List Lit)) := do
  let mut early : List (Property × List Lit) := []
  let mut before := start
  let mut parts : List Part := []
  let log := p.store.log
  let numbers := log.reverse.foldl (init := ([] : List Nat)) fun l e => match e with
    | .blur n _ | .unseen n => if l.contains n then l else l ++ [n]
    | _ => l
  for n in numbers do
    let from_ := log.dropWhile fun | .blur m _ | .unseen m => m != n | _ => true
    let rest := from_.dropWhile fun | .blur m _ | .unseen m => m == n | _ => false
    let some step := (← get).steps.find? (·.n = n) | continue
    let some needs := Step.runs s step during | continue
    let mut fine := true
    for k in s.known do
      if let some m ← holds s there k.q { p with store := { p.store with log := rest } } before then
        -- nothing else relies on a guess, and this one is lost
        if !k.guess then fine := false
        early := early ++ [(k.q, m)]
    if fine then
      before := before ++ [from_]
      parts := parts ++ needs.filter (!parts.contains ·)
  return (before, parts, early)

structure Verdict where
  /-- Those that may be broken, by what, and when. -/
  failed : List (Property × String × List Lit) := []
  /-- Those that don't hold when an outside contract or a loop takes over. The others may have failed only for that reason. -/
  early : List (Property × String × List Lit) := []
  parts : List Part := []

def outsiders (w : World) (who : List T := [sender, caller]) : List Fact := w.flatMap fun c => who.map fun t => { t := eqT t (lit (.principal c.id)), holds := false, quiet := true }

/-- A number may be signed after all. That it's an option instead of a response changes nothing: nobody has looked at what it is. -/
def guessed (g : Progress) : Bool := g.gaps.contains "a value of an unknown type, which is taken to be an unsigned number"

/-- Has nothing been written there that it reads? Then it holds if it did before. -/
def Known.same (k : Known) (log : List Entry) : Bool := log.all fun
  | .set c .. => !k.cells.contains c
  | .blur _ cs => cs.all (!k.cells.contains ·)
  | _ => false

/-- Do the properties hold after each way that `f` can end, if they do before? Calls with more than `short` ways to end are parts. -/
def keepsWith (s : Setting) (x : Part) (name : String) (short : Option Nat) : Verdict × Bool := Id.run do
  let s := match x.during with | some c => { s with known := s.known.filter (!·.needs.contains c) } | none => s
  let some fd := s.w.find x.self x.fn | return ({ failed := s.known.map (·.q, name, []) }, false)
  let go : M (Verdict × Bool) := do
    let args := (fd.params.zip fd.types).map fun (n, t) => app (.input n) [] (some (match t with | .trait _ => .principal | t => t))
    let start : Path := { facts := outsiders s.w }
    let rs ← run { w := s.w, self := x.self, sender := x.sender, caller := x.caller, short, env := fd.params.zip args } fd.body start
    let rs ← callFn.settleAll fd.kind start rs
    let mut out : Verdict := {}
    let there := s.below x.self ++ [x.sender, x.caller].flatMap fun t => match t.val with | some (.principal q) => s.below q | _ => []
    let g ← get
    if g.cut || guessed g then
      return ({ failed := s.known.map (·.q, s!"{name}, which isn't followed to its end: {if g.cut then "too long" else "unknown number"}", []) }, g.cut)
    for (p, e) in rs do
      if e matches .abort _ then continue
      if p.store.log.isEmpty then continue
      let (before, parts, early) ← settled s there x.during p [[]]
      out := { out with early := out.early ++ (early.filter fun (q, _) => out.early.all (·.1.name ≠ q.name)).map fun (q, m) => (q, s!"{name}, before a call or a loop in it", m), parts := out.parts ++ parts.filter fun y => !out.parts.contains y }
      for k in s.known do
        if out.failed.any (·.1.name = k.q.name) || k.same p.store.log then continue
        if let some m ← holds s there k.q p before then out := { out with failed := out.failed ++ [(k.q, name, m)] }
    return (out, false)
  return (go.run { fuel := budget }).1

/-- A function that writes nothing that the properties are about, in all that it runs here, can only change it through a contract that isn't
here and that calls back. These are its calls: each public function, for whom that contract was called. `none` if it does write there. -/
def untouched (s : Setting) (x : Part) : Option (List Part) := do
  let fns := reached s.w everyCall [(x.self, x.fn)] []
  let bodies := fns.filterMap fun (p, f) => (s.w.find p f).map fun fd => (p, fd.body)
  -- none was left out
  guard (bodies.all fun (p, e) => (e.calls s.w p).all fns.contains)
  let cells := s.known.flatMap (·.cells)
  guard (bodies.all fun (p, e) => (e.writes p).all (!cells.contains ·))
  let rec acts : Nat → Expr → Bool
    | 0, _ => true
    | _, .asContract .. | _, .asSelf _ => true
    | n + 1, e => (children e).any (acts n)
  let own := (bodies.filter (acts 1000 ·.2)).map fun (p, _) => lit (.principal p)
  let senders := ((if isOurs s.w x.sender then [x.sender] else []) ++ own).foldl (fun l t => if l.contains t then l else l ++ [t]) []
  return senders.flatMap fun t => s.entries.map ({ · with sender := t, during := x.during })

def keeps (s : Setting) (x : Part) (name : String) : Verdict := Id.run do
  let away := untouched s x
  if let some [] := away then return {}
  for short in [none, some 8, some 3] do
    let (v, cut) := keepsWith s x name short
    if !cut then return v
  let (v, cut) := keepsWith s x name (some 1)
  return match cut, away with
    | true, some parts => { parts }
    | _, _ => v

/-- Do they hold later, if nothing is called? -/
def later (s : Setting) : Verdict := Id.run do
  let old : Op → Option String
    | .stacksHeight => some "the block height before" | .burnHeight => some "the burn block height before"
    | .tenureHeight => some "the tenure height before" | .blockTime => some "the time before" | _ => none
  let before (t : T) : Option T := match t.head with
    | .op o => if fromChain o then some (app (.unknown 0 ((old o).getD (reprStr o))) t.args t.type) else none
    | .read _ .stxBalance _ | .read _ .stxAccount _ => some (app (.unknown 0 "STX before") t.args t.type)
    | _ => none
  let more : List Lit := [Op.stacksHeight, .burnHeight, .tenureHeight, .blockTime].filterMap fun o => do
    let now := opT o []
    return (opT .le [← before now, now], true)
  let go : M Verdict := do
    let mut out : Verdict := {}
    for k in s.known do
      if let some m ← holds s [] k.q {} [[]] (subst before) more then out := { out with failed := out.failed ++ [(k.q, "time", m)] }
    return out
  return (go.run { fuel := budget }).1

/-- The ways in which the deployment of `c` can succeed. -/
def deployment (w : World) (c : Contract) : M (List Path) := do
  let who := lit (.principal (.standard (principalCode c.id)))
  let mut ps : List Path := [{ store := { log := [.start c.id] } }]
  for (n, e) in c.init do
    let mut next : List Path := []
    for p in ps do
      for (q, e) in ← run { w, self := c.id, sender := who, caller := who } e p do
        if let .val t := e then next := next ++ [match n with | some n => q.write (.var c.id n) none t | none => q]
    ps := next
  return ps

/-- Do they hold once `c` is deployed? Nobody can call it before, so its own storage is as it left it. Its properties, and those
of others that need it, have to follow from that alone. Those that may hold already have to be kept, as by a call. -/
def deployed (s : Setting) (c : Contract) : Verdict := Id.run do
  -- but not those of contracts that can only be deployed later
  let mine := s.known.filter fun k => k.needs.contains c.id && (k.q.self = c.id || !(s.below k.q.self).contains c.id)
  let s := { s with known := s.known.filter (!·.needs.contains c.id) }
  let there := (s.below c.id).filter (· ≠ c.id)
  let name := match c.id with | .contract _ n => s!"the deployment of {n}" | _ => "deployment"
  let go : M Verdict := do
    let ps ← deployment s.w c
    if (← get).cut || guessed (← get) then return { failed := (mine ++ s.known).map (·.q, s!"{name}, which isn't followed to its end", []) }
    let mut out : Verdict := {}
    for p in ps do
      let own : Entry → Bool | .set d .. => owner? d = some c.id | .start _ => true | _ => false
      let log := p.store.log
      -- a loop that isn't followed may have changed its own storage, too, and then the order counts
      let mixed := log.any fun | .blur _ cs => cs.any (owner? · = some c.id) | _ => false
      for k in mine do
        if out.failed.any (·.1.name = k.q.name) then continue
        let p := { p with store := { p.store with log := if mixed then log else log.filter own ++ log.filter (!own ·) } }
        if let some m ← holds { s with known := [] } [] k.q p [] then out := { out with failed := out.failed ++ [(k.q, name, m)] }
      if log.all own then continue
      let (before, parts, early) ← settled s there c.id p [[]]
      out := { out with early := out.early ++ early.map fun (q, m) => (q, s!"{name}, before a call or a loop in it", m), parts := out.parts ++ parts }
      for k in s.known do
        if out.failed.any (·.1.name = k.q.name) then continue
        if let some m ← holds s there k.q p before then out := { out with failed := out.failed ++ [(k.q, name, m)] }
    return out
  return (go.run { fuel := budget }).1

/-- What a property reads, if it can be followed. -/
def about (w : World) (q : Property) : Option Known := Id.run do
  if q.noSum.isSome then return none
  let (t, g) := (q.formula w q.unknowns []).run { fuel := budget }
  let some t := t | return none
  -- what a value that is too long relies on can't be seen
  if guessed g || !g.long.isEmpty then return none
  let reads := (subterms t).filterMap readOf
  return some { q, reads := reads.filterMap fun (c, k) => k.map (c, ·), cells := ((subterms t).flatMap readCells).eraseDups, needs := q.needs w }

/-- No entry is more than the sum, and no two are together. This may not add them up, since that can abort, and then the law would say that it doesn't. -/
def lawsOf (w : World) (s : Sum) : List Known :=
  let first := s.fn.params
  let second := first.map ("other " ++ ·)
  let at_ (ps : List String) : Expr := .call s.called (ps.map .var)
  let law (n : String) (ps : List String) (types : List Shape) (body : Expr) := about w { self := s.self, called := s!"{n} law of {s.name}", sums := [s], law := true, fn := { kind := .readOnly, params := ps, types, body } }
  let same : Expr := .op .isEq [.tuple first (first.map .var), .tuple first (second.map .var)]
  (law "first" first s.fn.types (.op .le [at_ first, .call s.name []])).toList ++
  ((law "second" (first ++ second) (s.fn.types ++ s.fn.types) (.ite same (.lit (.bool true)) (.op .le [at_ second, .op .sub [.call s.name [], at_ first]]))).map ({ · with pairs := true })).toList

inductive Answer where
  | proved
  /-- A test that can't fail, unless one of these numbers in its own code is larger than what stands beside it, which aborts it. -/
  | unless (over : List (T × Int))
  /-- It couldn't be shown for this function, in this case. -/
  | open_ (at_ : String) (when_ : List Lit)

/-- Do they hold after these functions, and after those that this relies on? With the functions that were looked at. -/
def keepAll (s : Setting) (todo : List Part) (done : List Part := []) : Verdict × List Part := Id.run do
  let mut out : Verdict := {}
  let mut done := done
  let mut todo := todo.foldl (fun l x => if done.contains x || l.contains x then l else l ++ [x]) []
  let before := done.length
  for _ in [0:400] do
    let now := todo.take (400 + before - done.length)
    if now.isEmpty then break
    done := now.reverse ++ done
    todo := todo.filter (!done.contains ·)
    -- each on its own thread
    for v in now.map fun x => Task.spawn fun _ => keeps s x (match x.self with | .contract _ c => s!"{c}.{x.fn}" | _ => x.fn) do
      let v := v.get
      out := { failed := out.failed ++ v.failed, early := out.early ++ v.early }
      todo := v.parts.foldl (fun l y => if done.contains y || l.contains y then l else l ++ [y]) todo
  if !todo.isEmpty then out := { failed := s.known.map (·.q, "too many functions", []) }
  return (out, done)

/-! ## Tests -/

/-- Does this contract define `any-call` as it has to be? -/
def anyCall (c : Contract) : Bool := match lookup c.fns "any-call" with
  | some fd => fd.kind = .priv && fd.params.isEmpty && (fd.body matches .lit (.bool true))
  | none => false

/-- How often an expression names `any-call`. -/
partial def asks (e : Expr) : Nat := (if e matches .call "any-call" _ then 1 else 0) + ((children e).map asks).sum

/-- Does it name `any-call` where the contract acts as itself, or where what is moved is held against a limit? `touches` doesn't see that. -/
partial def asksAs (e : Expr) : Bool := match e with
  | .asContract .. | .asSelf _ | .restrict .. => 0 < asks e
  | _ => (children e).any asksAs

partial def callsTrait (e : Expr) : Bool := e matches .callTrait .. || (children e).any callsTrait

/-- That the test passes if `any-call` turns the storage `log` into `log'`. -/
def Property.relates (q : Property) (w : World) (log log' : List Entry) : M (Option T) := do
  let g ← get
  set { g with cut := false }
  let rs ← Explore.run { w, self := q.self, sender, caller, any := some (.state log'), test := true, env := q.fn.params.zip q.unknowns } q.fn.body { store := { log } }
  let new ← get
  modify ({ · with cut := g.cut })
  -- what a contract that isn't here says can change without a call to one that is
  if new.cut || g.gaps.length < new.gaps.length || rs.any (!·.1.steps.isEmpty) then return none
  return some <| orT <| rs.filterMap fun (p, e) => match e with
    | .val t | .ret t => some (andT ((p.facts.reverse.map fun f => if f.holds then f.t else notT f.t) ++ [isOkT t]))
    | _ => none

/-- Does the test pass for several calls together, if it does for each? This has to be a test that only looks at the storage. -/
def chains (s : Setting) (q : Property) : Bool :=
  let one : List Entry := [.unseen 1]
  let two : List Entry := .unseen 2 :: one
  let go : M Bool := do
    let some a ← q.relates s.w [] one | return false
    let some b ← q.relates s.w one two | return false
    let some c ← q.relates s.w [] two | return false
    return (← possible s (q.needs s.w) q [(a, true), (b, true), (c, false)] two [[], one]).isNone
  (go.run { fuel := budget, next := 3 }).1

/-- Is part of it left out, because all of it is longer than anyone would read? -/
partial def T.hasAlias (t : T) : Bool := t.head matches .alias _ || t.args.any T.hasAlias

/-- The number that is too large, and the largest that it can be, if this is what set off the abort. It has to be possible to write it down. -/
def tooLarge (f : Fact) : Option (T × Int) := if !f.quiet || T.hasAlias f.t then none else match f.t.head, f.t.args, f.holds with
  | .op .lt, [most, n], true => if n.val.isSome then none else match most.val with
    | some (.uint m) => if m = maxUint || m = 2 ^ 127 - 1 then some (n, m) else none
    | some (.int m) => if m = maxInt then some (n, m) else none
    | _ => none
  | _, _, _ => none

/-- What a test has when it can't fail: what makes a number in its own code too large, the calls that have to keep the properties, and those that
`any-call` has to stand for, too. -/
structure Passed where
  over : List (T × Int) := []
  parts : List Part := []
  also : List Part := []

/-- Can the test return an error, or abort in its own code, if all properties hold before? An abort because a number is too large is told apart.
`any` is what `any-call` stands for, and `matter` are the public functions that may change what the test looks at. If the test `chains`, then it passes for a loop or a contract that isn't here, too, provided that it does for all that may run in it: these are the
second list, after those that have to keep the properties. -/
def passes (s : Setting) (q : Property) (matter : List Part) (chain : Bool) (any : Option Part) (short : Option Nat) : Except (List Lit) Passed × Bool := Id.run do
  let shape : Shape → Option Shape := fun | .trait _ => some .principal | t => some t
  let there := q.needs s.w ++ (any.map (s.below ·.self)).getD []
  let any := any.bind fun x => (s.w.find x.self x.fn).map fun fd => Any.call x.self x.fn x.sender x.caller ((fd.params.zip fd.types).map fun (n, t) => app (.input s!"any-call {n}") [] (shape t))
  let go : M (Except (List Lit) Passed × Bool) := do
    let start : Path := { facts := outsiders s.w [sender, caller, sender', caller'] }
    let rs ← run { w := s.w, self := q.self, sender, caller, short, any, test := true, env := q.fn.params.zip q.unknowns } q.fn.body start
    let rs ← callFn.settleAll .priv start rs
    let g ← get
    if g.cut || guessed g then return (.error [], g.cut)
    let mut over : List (T × Int) := []
    let mut parts : List Part := []
    let mut also : List Part := []
    for (p, e) in rs do
      let wrong : List Lit := match e with | .val t | .ret t => [(isOkT t, false)] | .abort _ => []
      let (before, more, _) ← settled s there none p [[]]
      parts := parts ++ more.filter (!parts.contains ·)
      let mut said : List Lit := []
      if chain then
        for log in before do
          let n? := match log with | .blur n _ :: _ | .unseen n :: _ => some n | _ => none
          let some n := n? | continue
          let some step := g.steps.find? (·.n = n) | continue
          let some runs := Step.runs { s with entries := matter } step none | continue
          let rest := log.dropWhile fun | .blur m _ | .unseen m => m == n | _ => false
          let some t ← q.relates s.w rest log | continue
          said := said ++ [(t, true)]
          -- others can call as well, unless only functions that are here run
          let calls := matter.flatMap fun x => (([sender, sender'] ++ if isOurs s.w step.sender then [step.sender] else []).map fun t => { x with sender := t, caller := caller' })
          also := (runs ++ if step.part.isSome then [] else calls).foldl (fun l x => if l.contains x then l else l ++ [x]) also
      if let some m ← possible s there q (p.facts.map Lit.ofFact ++ wrong ++ said) p.store.log before then
        match (if e matches .abort .overflow then p.trigger.bind tooLarge else none) with
        | some n => if !over.contains n then over := over ++ [n]
        | none => return (.error m, false)
    -- if it can't end in another way, or only with `(ok false)` for a case that doesn't count, then nothing was shown
    if !over.isEmpty then
      let mut ends := false
      for (p, e) in rs do
        let some t := (match e with | .val t | .ret t => some t | .abort _ => none) | continue
        let counts : List Lit := if (innerT t).type = some .bool then [(innerT t, true)] else []
        if !ends then ends := (← possible s there q (p.facts.map Lit.ofFact ++ counts) p.store.log [[]]).isSome
      if !ends then return (.error [], false)
    return (.ok { over, parts, also }, false)
  return (go.run { fuel := budget }).1

/-- Can the test fail? Then the answer says for which function in the place of `any-call`, and when. -/
def testAnswer (s : Setting) (q : Property) (all : List Part) (done : List Part) : Answer × List Part := Id.run do
  let some c := s.w.contract q.self | return (.open_ "the test itself" [], done)
  let bodies := (reached s.w everyCall [(q.self, q.called)] []).filterMap fun (p, f) => (s.w.find p f).map fun fd => (p, f, fd)
  let n := asks q.fn.body
  if !q.sums.isEmpty || q.noSum.isSome then return (.open_ "the test itself, since only an invariant- can use a sum-of-" [], done)
  if n > 0 && !anyCall c then return (.open_ "the test itself, which needs (define-private (any-call) true)" [], done)
  if asksAs q.fn.body then return (.open_ "the test itself, which may not use any-call in as-contract or restrict-assets?" [], done)
  if anyCall c && (n > 1 || bodies.any fun (p, f, fd) => p = q.self && f ≠ q.called && asks fd.body > 0) then return (.open_ "the test itself, which may use any-call only once and not in another function" [], done)
  let cells := (bodies.flatMap fun (p, _, fd) => touches p fd.body).eraseDups
  -- a contract that isn't here may look at anything
  let far := bodies.any fun (p, _, fd) => callsTrait fd.body || (fd.body.calls s.w p).any fun (q, f) => (s.w.find q f).isNone
  let matter := if far then all else all.filter fun x =>
    -- it can't change what the test looks at, so that is as if nothing had happened
    let writes := loopCells s.w x.self x.fn
    !(writes.all (!cells.contains ·) && changesOnly s.w x.self x.fn writes)
  -- a contract that isn't here can move STX by itself
  let chain := n = 1 && !cells.contains .stx && (bodies.all fun (p, _, fd) => fd.kind != .pub && (fd.body.writes p).isEmpty) && chains s q
  let mut done := done
  let mut over : List (T × Int) := []
  let mut seen : List (Option Part) := []
  let mut todo : List (Option Part) := none :: if n = 0 then [] else matter.map some
  for _ in [0:1000] do
    let x :: rest := todo | break
    todo := rest
    if seen.contains x then continue
    seen := x :: seen
    let name := match x with | some { self := .contract _ c, fn, .. } => s!"{c}.{fn} as any-call" | _ => "the test itself"
    let mut last : Except (List Lit) Passed × Bool := (.error [], true)
    for short in [none, some 8, some 3, some 1] do
      last := passes s q matter chain x short
      if !last.2 then break
    match last with
    | (.error m, cut) => return (.open_ (if cut then s!"{name}, which isn't followed to its end" else name) m, done)
    | (.ok { over := new, parts, also }, _) =>
      over := over ++ new.filter (!over.contains ·)
      let (v, kept) := if s.known.isEmpty then ({}, done) else keepAll s parts done
      if let some (_, at_, m) := v.failed.head? then return (.open_ at_ m, done)
      done := kept
      todo := todo ++ also.map some
  if !todo.isEmpty then return (.open_ "too many functions" [], done)
  return (if over.isEmpty then .proved else .unless over, done)

/-- All properties of these contracts, but those that are known to be `broken`, which would only stand in the way. -/
def prove (w : World) (broken : List String := []) (guess : Property → Bool := fun _ => false) : List (Property × Answer) := Id.run do
  let (tests, states) := ((properties w).filter fun q => !broken.contains q.name).partition (·.isTest)
  let all := states.map fun q => (q, (about w q).map ({ · with guess := guess q }))
  let mut answers : List (Property × Answer) := all.filterMap fun (q, k) => if k.isNone then some (q, .open_ s!"the property itself, {match q.noSum with | some e => s!"since {e}" | none => "which isn't followed to its end"}" []) else none
  let mut known := all.filterMap (·.2)
  let start (l : List Known) (answers : List (Property × Answer)) (v : Verdict) : List Known × List (Property × Answer) :=
    (l.filter fun k => v.failed.all (·.1.name ≠ k.q.name), answers ++ (v.failed.foldl (fun l f => if l.any fun g => g.1.name = f.1.name then l else l ++ [f]) []).map fun (q, a, m) => (q, .open_ a m))
  let under := w.map fun c => (c.id, below w c.id)
  let entries := w.flatMap fun c => c.fns.filterMap fun (n, f) => if f.kind = .pub then some (c.id, n) else none
  let laws := (states.flatMap (·.sums)).foldl (init := ([] : List Known)) fun l s =>
    if l.any fun k => k.q.self = s.self && k.q.sums.any (·.name = s.name) then l else l ++ lawsOf w s
  let mut kept : Setting × List Part := ({ w, known := [], under }, [])
  for _ in [0:all.length + 1] do
    if known.isEmpty then break
    let cells := (known.flatMap (·.cells)).eraseDups
    let entries : List Part := entries.filterMap fun (p, n) =>
      let writes := loopCells w p n
      -- it can't touch what they are about
      if writes.all (!cells.contains ·) && changesOnly w p n writes then none else some { self := p, fn := n, sender, caller }
    let s : Setting := { w, known, entries, under, laws }
    let mut out := later s
    for c in w do
      let v := deployed s c
      out := { failed := out.failed ++ v.failed, early := out.early ++ v.early, parts := out.parts ++ v.parts }
    let (v, seen) := keepAll s (entries ++ out.parts)
    out := { failed := out.failed ++ v.failed, early := out.early ++ v.early }
    kept := (s, seen)
    if out.failed.isEmpty then break
    let isGuess (f : Property × String × List Lit) := known.any fun k => k.guess && k.q.name = f.1.name
    out := if out.early.all isGuess then { failed := out.failed ++ out.early } else { failed := out.early }
    (known, answers) := start known answers out
    -- nothing else relied on those
    if out.failed.all isGuess then break
  let mut out := all.map fun (q, _) => (q, ((answers.find? (·.1.name = q.name)).map (·.2)).getD .proved)
  -- those that are left hold whenever a call starts
  let s := { kept.1 with known }
  for q in tests do
    let (a, done) := testAnswer s q (entries.map fun (p, f) => ⟨p, f, sender, caller, none⟩) (if known.isEmpty then [] else kept.2)
    kept := (kept.1, done)
    out := out ++ [(q, a)]
  return out

end Clarity.Prove
