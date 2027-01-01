import Clarity.Eval

/-!
# Looking for what a function can change

The definitions only. `Clarity.Effects` says what they mean, and proves it.
-/
namespace Clarity

/-- A place in storage: a data variable, a whole map, the balances of a token, its supply, the owners of a non-fungible token,
or everyone's STX and how much there is. -/
inductive Cell where
  | var (contract : Principal) (name : String)
  | map (contract : Principal) (name : String)
  | ft (contract : Principal) (token : String)
  | supply (contract : Principal) (token : String)
  | nft (contract : Principal) (token : String)
  | stx
deriving DecidableEq, Repr

/-- `s'` is `s`, except perhaps in `cells`, the events, and the record of tokens moved. -/
structure ChangedOnly (cells : List Cell) (s s' : State) : Prop where
  var : ∀ c n, .var c n ∉ cells → s'.var c n = s.var c n
  map : ∀ c n, .map c n ∉ cells → s'.map c n = s.map c n
  ft : ∀ c t, .ft c t ∉ cells → s'.ft c t = s.ft c t
  supply : ∀ c t, .supply c t ∉ cells → s'.supply c t = s.supply c t
  nft : ∀ c t, .nft c t ∉ cells → s'.nft c t = s.nft c t
  stx : .stx ∉ cells → s'.stx = s.stx
  stxSupply : .stx ∉ cells → s'.stxSupply = s.stxSupply
  block : s'.time = s.time ∧ s'.height = s.height ∧ s'.burnHeight = s.burnHeight ∧ s'.tenureHeight = s.tenureHeight ∧
    s'.chain = s.chain

/-- The cells a built-in can write when contract `self` runs it. -/
def Op.writes (self : Principal) : Op → List Cell
  | .varSet n _ => [.var self n]
  | .mapSet n .. | .mapInsert n .. | .mapDelete n _ => [.map self n]
  | .ftTransfer t => [.ft self t]
  | .ftMint t _ | .ftBurn t => [.ft self t, .supply self t]
  | .nftMint t _ | .nftTransfer t _ | .nftBurn t _ => [.nft self t]
  | .stxTransfer | .stxBurn => [.stx]
  | _ => []

abbrev Fn := Principal × String

/-- The contract whose storage this is. -/
def Cell.owner : Cell → Option Principal
  | .var p _ | .map p _ | .ft p _ | .supply p _ | .nft p _ => some p
  | .stx => none

/-- The addresses of its contracts. -/
abbrev World.ids (w : World) : List Principal := w.map (·.id)

/-! ## The check -/

/-- What is known about each name before running: its value, or `none`. -/
abbrev Known := List (String × Option Value)

/-- The value of an expression, where constants alone decide it. -/
def Expr.value (k : Known) : Expr → Option Value
  | .lit v => some v
  | .var n => match lookup k n with
    | some v => v
    | none => none
  | .op .isEq [a, b] => match a.value k, b.value k with
    | some a, some b => some (.bool (decide (a = b)))
    | _, _ => none
  | .ite c a b => match c.value k with
    | some (.bool true) => a.value k
    | some (.bool false) => b.value k
    | _ => none
  | _ => none

section
variable (w : World) (any : String → Bool) (cells : List Cell) (sub : Principal → String → List (Option Value) → Bool) (self : Principal)

mutual
/-- Every write in the expression is in `cells`, `sub` accepts every call in it, and the model has every form it uses.
A call through a trait passes if its target is known. If it isn't, `any` has to allow the function for contracts outside the world, and `sub`
for all those inside. -/
def Expr.inside : Known → Expr → Bool
  | _, .lit _ | _, .var _ => true
  | k, .ret e | k, .tryE e => e.inside k
  | k, .let1 n a b => a.inside k && b.inside ((n, a.value k) :: k)
  | k, .seq a b | k, .unwrapE a b | k, .unwrapErrE a b => a.inside k && b.inside k
  | k, .ite a b c => a.inside k && match a.value k with
    | some (.bool true) => b.inside k
    | some (.bool false) => c.inside k
    | _ => b.inside k && c.inside k
  | k, .matchOpt a n b c => a.inside k && c.inside k && match a.value k with
    | some .none => true
    | _ => b.inside ((n, none) :: k)
  | k, .matchRes a n b m c => a.inside k && b.inside ((n, none) :: k) && c.inside ((m, none) :: k)
  | k, .op o es => (o.writes self).all (cells.contains ·) && insideAll k es
  | k, .tuple _ es => insideAll k es
  | k, .call f es => insideAll k es && sub self f (es.map (·.value k))
  | k, .callContract p f es => insideAll k es && sub p f (es.map (·.value k))
  | k, .callTrait x _ f es => insideAll k es && match lookup k x with
    | some (some (.principal p)) => sub p f (es.map (·.value k))
    | _ => any f && w.all fun c => match lookup c.fns f with
      | none => true
      | some fd => fd.params.length != es.length || sub c.id f (es.map (·.value k))
  | k, .asContract _ es b => insideAll k es && b.inside k
  | k, .restrict o _ es b => o.inside k && insideAll k es && b.inside k
  | k, .asSelf b => b.inside k
  | k, .fold f a b => sub self f [] && a.inside k && b.inside k
  | k, .map f es => sub self f [] && insideAll k es
  | k, .filter f a => sub self f [] && a.inside k
def insideAll : Known → List Expr → Bool
  | _, [] => true
  | k, e :: es => e.inside k && insideAll k es
end
end

/-- What a run is allowed to do. -/
structure Limits where
  /-- Where it may write. -/
  cells : List Cell
  /-- Functions of the world that it may call without a look inside, because they have a proof of their own. -/
  trusted : List Fn := []
  /-- Contracts it may not enter. -/
  avoid : List Principal := []
  /-- Trait arguments only ever name contracts of the world. Without this, a function that calls a contract its caller chose
  is refused: on the chain that contract can be any, and can call back into the world. -/
  closedWorld : Bool := false

/-- A call to `f` with these arguments, as far as they are known, stays within the limits. Calls are followed `n` deep. -/
def callInside (w : World) (l : Limits) : (n : Nat) → Principal → String → List (Option Value) → Bool
  | 0, _, _, _ => false
  | n + 1, p, f, vs => l.trusted.contains (p, f) && (w.find p f).isSome || !l.avoid.contains p && match w.find p f with
    | none => false
    | some fd => fd.body.inside w (fun _ => l.closedWorld) l.cells (callInside w l n) p (fd.params.zip vs)

/-- No call to `f` in contract `p` can change anything outside `cells`. -/
def changesOnly (w : World) (p : Principal) (f : String) (cells : List Cell) (closedWorld : Bool := false) : Bool :=
  callInside w { cells, closedWorld } 30 p f []

/-- No call to `f` in contract `p` can go beyond these limits, except inside the trusted functions. -/
def staysWithin (w : World) (p : Principal) (f : String) (l : Limits) : Bool := callInside w l 30 p f []

/-! ## Finding the cells

No theorem relies on this part: `changesOnly` checks its answer. -/

mutual
/-- The functions an expression calls. -/
def Expr.calls (w : World) (self : Principal) : Expr → List Fn
  | .lit _ | .var _ => []
  | .ret e | .tryE e => e.calls w self
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b => a.calls w self ++ b.calls w self
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.calls w self ++ b.calls w self ++ c.calls w self
  | .op _ es | .tuple _ es => callsAll w self es
  | .call f es => (self, f) :: callsAll w self es
  | .callContract p f es => (p, f) :: callsAll w self es
  | .callTrait _ _ f es => (w.filter fun c => (lookup c.fns f).isSome).map (fun c => (c.id, f)) ++ callsAll w self es
  | .asContract _ es b => callsAll w self es ++ b.calls w self
  | .fold f a b => (self, f) :: (a.calls w self ++ b.calls w self)
  | .restrict o _ es b => o.calls w self ++ callsAll w self es ++ b.calls w self
  | .asSelf b => b.calls w self
  | .map f es => (self, f) :: callsAll w self es
  | .filter f a => (self, f) :: a.calls w self
def callsAll (w : World) (self : Principal) : List Expr → List Fn
  | [] => []
  | e :: es => e.calls w self ++ callsAll w self es
end

/-- More calls than any project has: no contract is longer than 100,000 characters. -/
def everyCall : Nat := 100000000

/-- The functions that those in `todo` can reach, as far as `fuel` goes. -/
def reached (w : World) : (fuel : Nat) → (todo done : List Fn) → List Fn
  | 0, _, done | _, [], done => done
  | n + 1, (p, f) :: todo, done =>
    if done.contains (p, f) then reached w n todo done else
    match w.find p f with
    | none => reached w n todo ((p, f) :: done)
    | some fd => reached w n (fd.body.calls w p ++ todo) ((p, f) :: done)

mutual
/-- The cells an expression writes itself, leaving out the functions it calls. -/
def Expr.writes (self : Principal) : Expr → List Cell
  | .lit _ | .var _ => []
  | .ret e | .tryE e | .filter _ e | .asSelf e => e.writes self
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => a.writes self ++ b.writes self
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.writes self ++ b.writes self ++ c.writes self
  | .op o es => o.writes self ++ writesAll self es
  | .restrict o _ es b => o.writes self ++ writesAll self es ++ b.writes self
  | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => writesAll self es
  | .asContract _ es b => writesAll self es ++ b.writes self
def writesAll (self : Principal) : List Expr → List Cell
  | [] => []
  | e :: es => e.writes self ++ writesAll self es
end

/-- The cells that a call to `f` could change, to pass to `changesOnly`: `#eval cellsWritten w p f`. -/
def cellsWritten (w : World) (p : Principal) (f : String) (closedWorld : Bool := false) : List Cell :=
  let all := ((reached w everyCall [(p, f)] []).flatMap fun (p, f) => match w.find p f with
    | none => []
    | some fd => fd.body.writes p).eraseDups
  if changesOnly w p f all closedWorld then all.filter fun c => !changesOnly w p f (all.erase c) closedWorld else all

end Clarity
