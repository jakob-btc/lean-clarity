import Clarity.Break

/-!
# Helper properties

A property may hold and still not follow from itself: "a fee is at most u55" needs "a fee that was asked for is at most u55", too. When a
proof fails, this makes guesses at what is missing. Some say that the case in which it failed can't occur, and others follow from
what a contract stores: identifiers that are below a counter, limits, maps that lead back to each other.

A guess is added to its contract as another `invariant-…` function, so it is proved like any other property, and is worth nothing if it isn't.
-/
namespace Clarity.Prove
open Clarity Explore

structure Helper where
  self : Principal
  fn : FnDef

/-- Nobody can write a function of this name. -/
def helperName (n : Nat) : String := s!"invariant- {n}"
def Property.isHelper (q : Property) : Bool := q.called.startsWith "invariant- "

def World.with_ (w : World) (hs : List Helper) : World := w.map fun c =>
  { c with fns := c.fns ++ hs.zipIdx.filterMap fun (h, i) => if h.self = c.id then some (helperName i, h.fn) else none }

def always : Expr := .lit (.bool true)
def opE (o : Op) (es : List Expr) : Expr := .op o es
/-- `e`, for what is in `o` if there is something. -/
def forSome (o : Expr) (name : String) (e : Expr) : Expr := .matchOpt o name e always

/-! ## From the case in which a proof failed -/

structure Turn where
  /-- What stands for the arguments of functions and properties. -/
  params : List (T × String × Shape) := []
  /-- What has to be there, and its name. -/
  opened : List (T × String × Expr) := []
  reads : Bool := false

/-- A term about the storage of `p`, as Clarity. Whatever a caller can choose becomes an argument. -/
partial def turn (p : Principal) (t : T) : StateT Turn Option Expr := do
  let any (_ : Unit) : StateT Turn Option Expr := do
    if let some (_, n, _) := (← get).params.find? (·.1 == t) then return .var n
    let some s := t.type | failure
    if s matches .nil then failure
    let n := s!"any-{(← get).params.length + 1}"
    modify fun g => { g with params := g.params ++ [(t, n, s)] }
    return .var n
  match t.head, t.args with
  | .lit v, _ => return .lit v
  | .input _, _ => any ()
  | .read q o _, as =>
    unless q = p || o matches .stxBalance do failure
    let es ← as.mapM (turn p)
    modify ({ · with reads := true })
    return .op o es
  | .sum q f _ _, _ => if q = p then modify ({ · with reads := true }); return .call f [] else failure
  | .op o, as => return .op o (← as.mapM (turn p))
  | .tuple ns, as => return .tuple ns (← as.mapM (turn p))
  | .ite, [a, b, c] => return .ite (← turn p a) (← turn p b) (← turn p c)
  | .inner, [a] =>
    if let some (_, n, _) := (← get).opened.find? (·.1 == a) then return .var n
    if a.isResponse != some false then failure
    let e ← turn p a
    let n := s!"value-{(← get).opened.length + 1}"
    modify fun g => { g with opened := g.opened ++ [(a, n, e)] }
    return .var n
  | _, _ => failure

/-- That this can't be so. -/
def never (p : Principal) (l : Lit) : Option Helper := do
  let e : StateT Turn Option Expr := do
    match l.1.head, l.1.args, l.2 with
    | .op .lt, [a, b], true => return opE .ge [← turn p a, ← turn p b]
    | .op .lt, [a, b], false => return opE .lt [← turn p a, ← turn p b]
    | .op .le, [a, b], true => return opE .gt [← turn p a, ← turn p b]
    | .op .le, [a, b], false => return opE .le [← turn p a, ← turn p b]
    | _, _, true => return opE .not [← turn p l.1]
    | _, _, false => turn p l.1
  let (e, g) ← e.run {}
  guard (g.reads && g.params.length ≤ 3)
  return { self := p, fn := { kind := .readOnly, params := g.params.map (·.2.1), types := g.params.map (·.2.2), body := g.opened.foldr (fun (_, n, o) e => forSome o n e) e } }

/-! ## From what a contract stores -/

def fieldsOf : Shape → List (String × Shape)
  | .field n t rest => (n, t) :: fieldsOf rest
  | _ => []

/-- Names that a contract is unlikely to have. Those that start with `any-` are the arguments. -/
def entry : String := "its-entry"
def other : String := "the-other"

/-- The parts of a value of this type, with their types. -/
def partsOf (e : Expr) (t : Shape) : List (Expr × Shape) := (e, t) :: (fieldsOf t).map fun (n, t) => (opE (.get n) [e], t)

/-- What may be true of the variables and maps in `cells`, going by their types. -/
def shapes (c : Contract) (cells : List Cell) (sums : List Sum := []) : List Helper := Id.run do
  let own (n : String) (f : Principal → String → Cell) := cells.contains (f c.id n)
  let vars := c.decls.vars.filter fun (n, _) => own n .var
  let maps := c.decls.maps.filter fun (n, _) => own n .map
  let numbers := (vars.filter (·.2 = .uint)).map fun (n, _) => opE (.varGet n) []
  let mut out : List Helper := []
  let put (ps : List (String × Shape)) (e : Expr) : Helper := { self := c.id, fn := { kind := .readOnly, params := ps.map (·.1), types := ps.map (·.2), body := e } }
  for (n, _) in vars do
    if let some (_, .lit v) := c.init.find? (·.1 = some n) then
      let x := opE (.varGet n) []
      if v matches .uint _ then out := out ++ [put [] (opE .le [x, .lit v])] ++ if v matches .uint 0 then [] else [put [] (opE .ge [x, .lit v])]
      out := out ++ [put [] (opE .isEq [x, .lit v])]
  for a in numbers do for b in numbers do
    if reprStr a ≠ reprStr b then out := out ++ [put [] (opE .le [a, b])]
  for s in sums do if s.self = c.id then for a in numbers do
    out := out ++ [put [] (opE .le [.call s.name [], a]), put [] (opE .isEq [.call s.name [], a])]
  let key (k : Shape) : List (String × Shape) × Expr := match fieldsOf k with
    | [] => ([("any-key", k)], .var "any-key")
    | fs => (fs.map fun f => (s!"any-{f.1}", f.2), .tuple (fs.map (·.1)) (fs.map fun f => .var s!"any-{f.1}"))
  let heights : List Expr := [.stacksHeight, .burnHeight, .tenureHeight, .blockTime].filterMap fun o =>
    if c.fns.any fun (_, f) => ((reprStr f.body).splitOn (reprStr o)).length > 1 then some (opE o []) else none
  for (m, k, v) in maps do
    let (ps, ke) := key k
    let here (e : Expr) := put ps (forSome (opE (.mapGet m k) [ke]) entry e)
    for (x, t) in ps.map fun (n, t) => (Expr.var n, t) do
      if t = .uint then
        out := out ++ [here (opE .gt [x, .lit (.uint 0)])]
        for a in numbers do out := out ++ [here (opE .le [x, a]), here (opE .lt [x, a])]
    for (x, t) in partsOf (.var entry) v do
      if t = .uint then
        out := out ++ [here (opE .gt [x, .lit (.uint 0)])]
        for a in numbers ++ heights do out := out ++ [here (opE .le [x, a])]
    -- maps that lead back to each other
    for (m', k', v') in maps do
      for (x, t) in partsOf (.var entry) v do
        let back : Option Expr := if t = k' && fieldsOf k' = [] then some x else match fieldsOf k' with | [(n, t')] => if t = t' then some (.tuple [n] [x]) else none | _ => none
        let some back := back | continue
        for (y, t) in partsOf (.var other) v' do for (n, tk) in ps do
          if t = tk then out := out ++ [here (.matchOpt (opE (.mapGet m' k') [back]) other (opE .isEq [y, .var n]) (.lit (.bool false)))]
  return out

/-! ## The search -/

/-- What these properties are about, and what is written along with it. -/
def around (w : World) (qs : List Property) : List Cell :=
  let cells := (qs.flatMap (·.sums.flatMap (·.cells)) ++ qs.flatMap fun q => (reached w everyCall [(q.self, q.called)] []).flatMap fun (p, f) => ((w.find p f).map fun fd => touches p fd.body).getD []).eraseDups
  let more := w.flatMap fun c => c.fns.flatMap fun (n, f) =>
    let ws := loopCells w c.id n
    if f.kind = .pub && ws.any cells.contains then ws ++ (reached w everyCall [(c.id, n)] []).flatMap fun (p, f) => ((w.find p f).map fun fd => touches p fd.body).getD [] else []
  (cells ++ more).eraseDups

/-- The fewest of `hs` with which `enough` holds, given that it does with all of them. -/
partial def fewest (enough : List Helper → Bool) (base hs : List Helper) (check : Bool) : List Helper :=
  if check && enough base then [] else
  match hs with
  | [] | [_] => hs
  | _ =>
    let (a, b) := (hs.take (hs.length / 2), hs.drop (hs.length / 2))
    let b' := fewest enough (base ++ a) b true
    let a' := fewest enough (base ++ b') a !b'.isEmpty
    a' ++ b'

/-- Can it be proved with the help of others, and how far? `rest` are those that are proved already, and `failed` says when it failed. -/
def help (w : World) (broken : List String) (rest : List Property) (goal : Property) (failed : List Lit) : Option (List Helper × Answer) := Id.run do
  let cells := around w [goal]
  -- those about something else would only make it slower
  let far := rest.filter fun q => (about w q).all fun k => !k.cells.any cells.contains
  let skip := broken ++ ((properties w).filter fun q => q.name ≠ goal.name && (!rest.any (·.name = q.name) || far.any (·.name = q.name))).map (·.name)
  let mut tried : List String := []
  let mut kept : List Helper := []
  let mut failed := failed
  let mut shaped := false
  for round in [0:12] do
    -- the few that the failure points at come first, for as long as they help
    let new := failed.flatMap (fun l => w.filterMap fun c => never c.id l) ++ if !shaped then [] else
      let seen := (((about w goal).map (·.cells)).getD [] ++ (failed.flatMap (subterms ·.1)).flatMap readCells).eraseDups
      (w.flatMap fun c => shapes c seen goal.sums)
    let mut fresh : List Helper := []
    for h in new do
      let id := reprStr (h.self, h.fn)
      if !tried.contains id then
        tried := id :: tried
        fresh := fresh ++ [h]
    if fresh.isEmpty then
      if shaped then break
      shaped := true
      continue
    -- most guesses are wrong, and a few calls show it
    let w' := World.with_ w fresh
    let wrong := search w' ((properties w').filter (·.isHelper)) (3 + round) 150
    let ok := fresh.zipIdx.filterMap fun (h, i) => if (properties w').any fun q => q.self = h.self && q.called = helperName i && wrong.any (·.1 = q.name) then none else some h
    let all := kept ++ ok
    let w' := World.with_ w all
    let place (q : Property) : Option Nat := (List.range all.length).find? fun i => q.called = helperName i
    -- each on its own at first, and then with those that hold
    let mut sure : List Nat := List.range kept.length
    let mut told : List (Property × Answer) := []
    for _ in [0:3] do
      let known := sure
      told := prove w' skip fun q => (place q).any (!known.contains ·)
      sure := told.filterMap fun (q, a) => if a matches .proved then place q else none
      if sure.length = known.length then break
    let had := sure
    let before := kept.length
    kept := all.zipIdx.filterMap fun (h, i) => if had.contains i then some h else none
    -- now none of them is a guess: each is proved like any property of the project, or this doesn't count
    let said (hs : List Helper) : Option Answer :=
      let told := prove (World.with_ w hs) skip
      if told.all fun (q, a) => !q.isHelper || a matches .proved then (told.find? (·.1.name = goal.name)).map (·.2) else none
    let answer : Option Answer := (told.find? (·.1.name = goal.name)).map (·.2)
    -- fewer helpers may not make the answer weaker
    let enough (hs : List Helper) : Bool := match said hs with
      | some .proved => true
      | some (.unless _) => !(answer matches some .proved)
      | _ => false
    let with_ (hs : List Helper) : Option (List Helper × Answer) := if enough hs then (said hs).map (hs, ·) else none
    match answer with
    | some .proved | some (.unless _) =>
      return with_ (let few := fewest enough [] kept true; if enough few then few else kept)
    | some (.open_ _ m) =>
      -- with many at once it may only have taken too long
      if before < kept.length && 1 < kept.length then if let some h := kept.find? (enough [·]) then return with_ [h]
      failed := m
      if kept.length = before then if shaped then break else shaped := true
    | none => return none
  return none

/-- What can be proved after all, and with what help, which is proved as well, each on its own thread. `told` is what `prove` said without the `broken` ones. -/
def helpAll (w : World) (broken : List String) (told : List (Property × Answer)) : List (Property × Task (Option (List Helper × Answer))) :=
  let rest := told.filterMap fun (q, a) => if a matches .proved && !q.isTest then some q else none
  told.filterMap fun (q, a) => match a with
    -- if a function can't be followed, there is no case to learn from
    | .open_ at_ m => if broken.contains q.name || (at_.splitOn "isn't followed").length > 1 then none else some (q, Task.spawn fun _ => help w broken rest q m)
    | _ => none

end Clarity.Prove
