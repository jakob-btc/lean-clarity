import Clarity.Explore

/-!
# What a transaction can pay

`payments w p f` lists what leaves whom when a transaction calls `f` and succeeds, from the outcomes that `Clarity.Explore` finds. That is
what post-conditions limit: the chain adds up what each address sends of each token, burns included, and doesn't look at who gets it.

Nothing here is proven. `scripts/post-conditions.sh` holds it against the calls recorded on the VM.
-/
namespace Clarity.Explore
open Clarity

/-- How much of a token or of STX, or which item. -/
inductive Much where
  /-- `exact` if it is always the one amount in `tops`. Otherwise it is at most the largest of them. -/
  | sum (tops : List T) (exact : Bool)
  /-- `always` if it moves in any case. -/
  | item (which : T) (always : Bool)

structure Payment where
  asset : Asset
  payer : T
  much : Much

structure Payments where
  list : List Payment
  /-- Can it succeed? -/
  succeeds : Bool
  /-- For the names that the source gives to terms. -/
  from_ : Explored

/-- Does it stand for something that isn't followed, or that can't be written down? -/
partial def T.isDark (t : T) : Bool := (match t.head with
  | .result .. | .unknown .. | .loop .. | .alias _ | .sum .. => true
  | .read _ _ later => later != 0
  | _ => false) || t.args.any T.isDark

/-- Can it change between two transactions? -/
partial def T.changes (t : T) : Bool := (match t.head with
  -- a constant that is read while the contract is deployed
  | .read _ (.varGet n) _ => !n.endsWith "#"
  | .read .. => true
  | .op o => fromChain o
  | _ => false) || t.args.any T.changes

/-- Every sum in it in its shortest form: a fee and the rest are the whole. -/
partial def tidy (t : T) : T :=
  let t := match t.head with
    | .op o => if t.type = some .uint && t.args.all isNumber then opT o (t.args.map tidy) else t
    | _ => t
  if t.type != some .uint then t else
  let l := linear t
  let side (sign : Int) : List T := l.terms.filterMap fun (t, c) => if 0 < sign * c then some (opT .mul [t, num (sign * c).toNat]) else none
  let whole (ts : List T) (n : Int) : T := opT .add (ts ++ [num n.toNat])
  let more := side (-1)
  let s := if more.isEmpty && 0 ≤ l.const then whole (side 1) l.const else opT .sub [whole (side 1) l.const, whole more (-l.const)]
  if s.size < t.size then s else t

/-- The parts that may have no value, such as what is in an entry that isn't there, a quotient by zero or a negative difference. -/
partial def T.partials (t : T) : List T := match t.head, t.args with
  | .lit _, _ | .input _, _ => []
  -- an optional value is looked into only if it is there
  | .ite, [c, a, b] => c.partials ++ (a.partials.filter fun x => !(x.head matches .inner && x.args.any (isSomeT · == c))) ++ b.partials
  | .op .div, [a, b] | .op .mod, [a, b] => (if b.val.any fun | .uint n => n != 0 | _ => false then [] else [t]) ++ a.partials ++ b.partials
  | .read .., as | .tuple _, as | .and, as | .or, as => as.flatMap T.partials
  | .op o, as => (if o matches .add | .mul | .get _ | .mkSome | .mkOk | .mkErr | .isSome | .isNone | .isOk | .isErr | .isEq | .not | .lt | .le | .merge | .mkList | .len | .defaultTo || fromChain o then [] else [t])
    ++ as.flatMap T.partials
  | _, as => t :: as.flatMap T.partials

/-- What has a value if `t` has one. -/
partial def T.needs (t : T) : List T := t :: match t.head, t.args with
  | .ite, c :: _ | .and, c :: _ | .or, c :: _ => c.needs
  | _, as => as.flatMap T.needs

/-- Is `a` never more than `b`, and does `b` have a value whenever `a` has? Only if that shows at once. -/
def T.within (a b : T) : Bool :=
  let l := (linear b).add (linear a) (-1)
  a == b || 0 ≤ l.const && (l.terms.all fun (t, c) => 0 ≤ c && t.type = some .uint) &&
    -- a difference that isn't less than `a` isn't negative
    ((if b.head = .op .sub then b.args.flatMap T.partials else b.partials).all a.needs.contains)

def largest (ts : List T) : List T := ts.foldl (init := []) fun l t => if l.any (t.within ·) then l else l.filter (!·.within t) ++ [t]

/-- What the caller of a part has instead of its arguments and of the storage that it finds. -/
partial def T.inPlace (t : T) (args : List (String × T)) (log : List Entry) : T :=
  let as := t.args.map (·.inPlace args log)
  match t.head, as with
  | .input n, _ => (args.lookup n).getD t
  | .read p o 0, as =>
    let cell : Option Cell := match o with
      | .varGet n => some (.var p n) | .mapGet n _ => some (.map p n) | .ftBalance n => some (.ft p n) | .ftSupply n => some (.supply p n)
      | .nftOwner n _ => some (.nft p n) | .stxBalance => some .stx | _ => none
    match cell with
    | some c => readCell { store := { log } } c as.head? o t.type
    | none => if log.isEmpty then app t.head as t.type else app (.unknown 0 "after a step") as t.type
  -- a burn lowers it
  | .op .stxSupply, _ => if log.any (fun | .set .stx .. | .unseen _ => true | .blur _ cs => cs.contains .stx | _ => false) then app (.unknown 0 "after a step") [] t.type else t
  | .op o, _ => opT o as
  | .tuple ns, _ => tupleT (ns.zip as)
  | .inner, [a] => innerT a
  | .innerErr, [a] => innerErrT a
  | .ite, [c, a, b] => iteT c a b
  | .and, _ => andT as
  | .or, _ => orT as
  | h, _ => app h as t.type

/-- What one way to end pays: amounts by token and payer, and items. -/
abbrev Bill := List Payment

def Payment.with_ (a b : Payment) : Bool := a.asset = b.asset && a.payer == b.payer && match a.much, b.much with
  | .item i _, .item j _ => i == j
  | .sum .., .sum .. => true
  | _, _ => false

/-- How many different amounts there may be. More would help nobody. -/
def mostAmounts : Nat := 4

/-- One after the other. -/
def Bill.add (b : Bill) (p : Payment) : Bill :=
  if !b.any p.with_ then b ++ [p] else b.map fun q => if !p.with_ q then q else { q with much := match q.much, p.much with
    | .sum xs e, .sum ys f => .sum (largest (xs.flatMap fun x => ys.map fun y => tidy (addT x y))) (e && f)
    | .item i a, .item _ b => .item i (a || b)
    | m, _ => m }

/-- One or the other. -/
def Bill.or (a b : Bill) : Bill :=
  let only (x y : Bill) : Bill := (x.filter fun p => !y.any p.with_).map fun p => { p with much := match p.much with
    | .sum xs _ => .sum xs false
    | .item i _ => .item i false }
  a.filterMap (fun p => (b.find? p.with_).map fun q => { p with much := match p.much, q.much with
    | .sum xs e, .sum ys f => .sum (largest (xs ++ ys)) (e && f && xs.length = 1 && ys.length = 1 && (xs.zip ys).all fun (x, y) => x == y)
    | .item i a, .item _ b => .item i (a && b)
    | m, _ => m }) ++ only a b ++ only b a

/-- What isn't followed but doesn't matter here: the calls are looked at one by one, and both answers to a `whether` are among the outcomes. -/
def noMatter (gap : String) : Bool := gap.startsWith "a call to " || gap.startsWith "whether " || gap = "stx-liquid-supply"

/-- The steps whose effects are left at the end, the first one first. -/
def Outcome.stepsLeft (o : Outcome) : List Nat := (o.store.log.reverse.filterMap fun | .blur n _ | .unseen n => some n | _ => none).eraseDups

/-- Why there is no suggestion. `tooLong` if following less may still give one. -/
structure Why where
  text : String
  tooLong : Bool := false
deriving Inhabited

/-- With what is known of other functions so far, by how much of them was followed. -/
abbrev Told := List ((Principal × String × Option Nat × Bool) × Except Why Payments)
abbrev Pay := ExceptT Why (StateM Told)

mutual
/-- What `f` pays, or why that can't be told. `direct` for a transaction, where `tx-sender` makes the call. -/
partial def paymentsWith (w : World) (p : Principal) (f : String) (short : Option Nat) (direct : Bool) (depth : Nat) : Pay Payments := do
  let e := exploreWith w p f 60000 short direct direct
  let good := e.outcomes.filter fun o => match o.result with
    | .abort _ => false
    | .val t | .ret t => !((w.find p f).any (·.kind = .pub) && t.view matches .err _)
  -- a way to succeed that calls something unknown is enough to know that there is no answer
  for o in good do
    for n in o.stepsLeft do if let some s := e.steps.find? (·.n = n) then if s.part.isNone then throw ⟨s!"it makes {s.what}", false⟩
  if e.cut then throw ⟨"it has too many ways to end", true⟩
  if let some g := e.gaps.find? (!noMatter ·) then throw ⟨s!"there is {g}", false⟩
  let bills ← good.mapM (bill w e short depth)
  let list := match bills with
    | [] => []
    | b :: bs => bs.foldl Bill.or b
  let list := list.map fun q => { q with much := match q.much with
    | .sum (x :: y :: xs) exact => .sum ((x :: y :: xs).filter (· != num 0)) exact
    | m => m }
  for q in list do
    let ts := q.payer :: match q.much with | .sum xs _ => xs | .item i _ => [i]
    if ts.any T.isDark then throw ⟨"what it pays depends on a step that isn't followed", false⟩
    if let .sum xs _ := q.much then if mostAmounts < xs.length then throw ⟨"it can pay too many different amounts", false⟩
  return { list, succeeds := !good.isEmpty, from_ := e }

partial def bill (w : World) (e : Explored) (short : Option Nat) (depth : Nat) (o : Outcome) : Pay Bill := do
  let mut out : Bill := []
  -- the source may compare the payer with the caller
  let who (t : T) : T := if !o.when_.isEmpty && o.when_.all fun way => ({ facts := way } : Path).decide (eqT t sender) = some true then sender else t
  for a in o.store.acts.reverse do
    match a with
    | .move a x src _ | .burn a x src => out := out.add ⟨a, who src, if a matches .nft .. then .item x true else .sum [tidy x] true⟩
    | _ => pure ()
  for n in o.stepsLeft do
    let some s := e.steps.find? (·.n = n) | throw ⟨"it takes a step that isn't followed", false⟩
    let some (q, f) := s.part | throw ⟨s!"it makes {s.what}", false⟩
    if depth = 0 then throw ⟨"its calls are nested too deep", false⟩
    let part ← parts w q f short (depth - 1)
    unless part.list.isEmpty do
      unless s.expr matches .call .. | .callContract .. do throw ⟨s!"it pays in a loop, in {f}", false⟩
      let args := part.from_.params.zip s.args ++ [("tx-sender", s.sender), ("contract-caller", s.caller)]
      for x in part.list do
        let put (t : T) := t.inPlace args s.log
        out := out.add ⟨x.asset, who (put x.payer), match x.much with
          | .sum xs exact =>
            let ys := xs.map (tidy ∘ put)
            -- it may pay nothing, and then there may be no such amount to add
            .sum (largest (if !exact && ys.any (!·.partials.isEmpty) then num 0 :: ys else ys)) exact
          | .item i always => .item (put i) always⟩
  return out

/-- With every call followed, or else with fewer. -/
partial def parts (w : World) (p : Principal) (f : String) (first : Option Nat) (depth : Nat) (direct : Bool := false) : Pay Payments := do
  let key := (p, f, first, direct)
  if let some (_, x) := (← getThe Told).find? (·.1 = key) then return ← ExceptT.mk (pure x)
  let mut out : Except Why Payments := .error ⟨"", true⟩
  for short in [none, some 8, some 3, some 1].dropWhile (· != first) do
    out ← ExceptT.lift (paymentsWith w p f short direct depth).run
    unless out matches .error ⟨_, true⟩ do break
  modifyThe Told ((key, out) :: ·)
  ExceptT.mk (pure out)
end

/-- What a transaction pays that calls each of these public functions and succeeds, or why that can't be told. -/
def paymentsAll (w : World) (p : Principal) (fs : List String) : List (String × Except String Payments) :=
  let all : StateM Told (List (String × Except String Payments)) := fs.mapM fun f => do
    return (f, (← (parts w p f none 12 true).run).mapError (·.text))
  (all.run []).1
def payments (w : World) (p : Principal) (f : String) : Except String Payments := match paymentsAll w p [f] with
  | (_, x) :: _ => x
  | [] => .error ""

/-- Can these be the same address? The chain then adds up what both pay. A contract doesn't send a transaction. -/
def maybeSame (a b : T) : Bool := match a.val, b.val with
  | some x, some y => x = y
  | some (.principal (.contract ..)), none => b != sender
  | none, some (.principal (.contract ..)) => a != sender
  | _, _ => true

/-! ## The chain's rule -/

/-- A post-condition with its numbers. -/
inductive Limit where
  | amount (a : Asset) (payer : Principal) (n : Nat) (exact : Bool)
  | item (a : Asset) (payer : Principal) (which : Value) (always : Bool)

/-- Two payers of a token that are one address for these inputs, though `maybeSame` rules it out. -/
def missed (ps : List Payment) (i : Inputs) : Bool := ps.any fun a => ps.any fun b =>
  a.asset = b.asset && a.payer != b.payer && !maybeSame a.payer b.payer && match a.payer.value i, b.payer.value i with
    | some x, some y => x == y
    | _, _ => false

/-- What these payments come to for given inputs, with those of one address added up. An amount that can't be worked out belongs to a way to
end that these inputs don't lead to. -/
def limits (ps : List Payment) (i : Inputs) : List Limit := ps.foldl (init := []) fun ls p =>
  match p.payer.value i, p.much with
  | some (.principal who), .sum tops exact =>
    let ns := tops.filterMap fun t => match t.value i with | some (.uint n) => some n | _ => none
    if ns.isEmpty then ls else
    let n := ns.foldl max 0
    if ls.any fun | .amount a q .. => a = p.asset && q = who | _ => false then ls.map fun
      | .amount a q m e => if a = p.asset && q = who then .amount a q (m + n) (e && exact) else .amount a q m e
      | l => l
    else ls ++ [.amount p.asset who n exact]
  | some (.principal who), .item t always => match t.value i with
    | some v => ls ++ [.item p.asset who v always]
    | none => ls
  | _, _ => ls

/-- A limit that isn't kept. -/
def broken (ls : List Limit) (s : State) : Option String :=
  let sent (a : Asset) (who : Principal) : Nat := match a with
    | .stx => (s.stxMoved.filter (·.1 = who)).foldl (fun n x => n + x.2) 0
    | .ft p t => (s.moved.filter fun (w, q, u, _) => w = who && q = p && u = t).foldl (fun n x => n + x.2.2.2) 0
    | .nft .. => 0
  let gone (a : Asset) (who : Principal) (v : Value) : Bool := s.nftMoved.any fun (w, q, u, x) => w = who && a = .nft q u && x == v
  ls.findSome? fun
    | .amount a who n exact => let m := sent a who; if if exact then m = n else m ≤ n then none else some s!"{who.text} sends {m}, not {if exact then "" else "at most "}{n}"
    | .item a who v always => if !always || gone a who v then none else some s!"{who.text} keeps an item"

/-- Why the chain refuses a transaction that moves what `s` says, in the mode that denies all else. As `check_transaction_postconditions` in
stacks-core. -/
def refuses (ls : List Limit) (s : State) : Option String :=
  let listed (a : Asset) (who : Principal) : Bool := ls.any fun | .amount b q .. => a = b && q = who | _ => false
  broken ls s <|> (s.stxMoved.findSome? fun (who, _) => if listed .stx who then none else some s!"{who.text} sends STX") <|>
    (s.moved.findSome? fun (who, p, t, _) => if listed (.ft p t) who then none else some s!"{who.text} sends {t}") <|>
    s.nftMoved.findSome? fun (who, p, t, v) => if ls.any fun | .item a q x _ => a = .nft p t && q = who && x == v | _ => false then none else some s!"{who.text} sends an item of {t}"

end Clarity.Explore
