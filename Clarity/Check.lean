import Clarity.Eval

/-!
# What the loader checks

The VM's values carry types, and joining two types can change a value: `(append (list {a: u1}) {a: u1, b: u2})` drops `b`
without a word. Values here carry no types, so the model would keep it. Rather than follow the VM there, the loader works out
the types and refuses a contract where tuples with different fields come together in a place that joins their types. It's fine
to read a field that all of them have, as in `(get a (if … {a: u1} {a: u1, b: u2}))`. It also refuses a contract where two
contracts passed as traits are compared, which the VM does by trait as well as by address.

This assumes a contract that the VM has accepted. It is not a type checker: it gives no error for most mistakes.
-/
namespace Clarity

namespace Ty

partial def text : Ty → String
  | any => "?" | never => "nothing" | trait n => s!"<{(n.map (·.2)).getD "…"}>"
  | atom n => n
  | opt t => s!"(optional {t.text})"
  | resp a b => s!"(response {a.text} {b.text})"
  | list t => s!"(list {t.text})"
  | tuple fs => "{" ++ ", ".intercalate (fs.map (·.1)) ++ "}"
  | mixed fs => "{" ++ ", ".intercalate (fs.map (·.1) ++ ["…"]) ++ "}"

partial def hasTrait : Ty → Bool
  | trait _ => true
  | opt t | list t => t.hasTrait
  | resp a b => a.hasTrait || b.hasTrait
  | tuple fs | mixed fs => fs.any (·.2.hasTrait)
  | _ => false

partial def isMixed : Ty → Bool
  | mixed _ => true
  | opt t | list t => t.isMixed
  | resp a b => a.isMixed || b.isMixed
  | tuple fs => fs.any (·.2.isMixed)
  | _ => false

/-- The type of a value that has either type. The VM leaves such a value alone. -/
partial def join : Ty → Ty → Except String Ty
  | never, t | t, never => .ok t
  | atom a, atom b => if a == b then .ok (atom a) else unclear (atom a) (atom b)
  | trait a, trait b => .ok (trait (if a == b then a else none))
  | trait _, atom "principal" | atom "principal", trait _ => .ok (trait none)
  | opt a, opt b => return opt (← join a b)
  | resp a b, resp c d => return resp (← join a c) (← join b d)
  | list a, list b => return list (← join a b)
  | tuple a, tuple b =>
    if a.map (·.1) == b.map (·.1) then return tuple (← common a b) else return mixed (← common a b)
  | tuple a, mixed b | mixed a, tuple b | mixed a, mixed b => return mixed (← common a b)
  | a, b => unclear a b
where
  unclear (a b : Ty) := .error s!"can't tell the type of a value that is {a.text} or {b.text}"
  common (a b : List (String × Ty)) := a.filterMapM fun (n, t) => match b.lookup n with
  | some u => return some (n, ← join t u)
  | none => return none

/-- Values of these types become one type, for which the VM may drop fields. -/
def merge (a b : Ty) : Except String Ty := do
  let t ← join a b
  if t.isMixed then throw s!"tuples with different fields come together, {a.text} and {b.text}; the VM may drop some, which isn't modelled"
  return t

def mergeAll (ts : List Ty) : Except String Ty := ts.foldlM merge never

def uint := atom "uint"
def int := atom "int"
def bool := atom "bool"
def principal := atom "principal"
def buff := atom "buff"

/-- The type of a sequence's items. An item of a buffer or string is one too. -/
def item : Ty → Ty
  | list t => t
  | atom n => atom n
  | never => never
  | _ => any

end Ty

/-- Without the lengths. -/
def Shape.ty : Shape → Ty
  | .uint => .uint | .int => .int | .bool => .bool | .principal => .principal | .trait t => .trait t
  | .buff _ => .buff | .ascii _ => .atom "string-ascii" | .utf8 _ => .atom "string-utf8"
  | .opt t => .opt t.ty | .resp a b => .resp a.ty b.ty | .list _ t => .list t.ty
  | .field n t rest => .tuple ((n, t.ty) :: match rest.ty with | .tuple fs => fs | _ => [])
  | .nil => .tuple []

partial def Value.ty : Value → Except String Ty
  | .uint _ => .ok .uint | .int _ => .ok .int | .bool _ => .ok .bool | .principal _ => .ok .principal
  | .buff _ => .ok .buff | .ascii _ => .ok (.atom "string-ascii") | .utf8 _ => .ok (.atom "string-utf8")
  | .none => .ok (.opt .never)
  | .some v => return .opt (← v.ty)
  | .ok v => return .resp (← v.ty) .never
  | .err v => return .resp .never (← v.ty)
  | .tuple fs => return .tuple (← fs.mapM fun (n, v) => return (n, ← v.ty))
  | .list vs => return .list (← Ty.mergeAll (← vs.mapM Value.ty))

namespace Check

/-- The types that functions were found to return, and those that the current one returns early. -/
structure Found where
  fns : List ((Principal × String) × Ty) := []
  returns : Ty := .never
  /-- For each call through a trait: the function it is in, the variable that holds the contract, and the trait. -/
  traits : List (((Principal × String) × String) × TraitId) := []
  /-- The function being looked into, unless it's what deployment runs. -/
  at_ : Principal × String := (.standard 0, "")
  /-- The functions being looked into. -/
  busy : List (Principal × String) := []

abbrev M := StateT Found (Except String)

def early (t : Ty) : M Unit := do
  let r ← Ty.join (← get).returns t
  modify fun f => { f with returns := r }

def compared (ts : List Ty) : M Ty := do
  if ts.any Ty.hasTrait then throw "contracts passed as traits are compared; compare their contract-of instead"
  Ty.mergeAll ts

def pureOp (o : PureOp) (ts : List Ty) : M Ty := do
  let first := ts.headD .any
  match o, ts with
  | .toInt, _ | .buffToIntBe, _ | .buffToIntLe, _ => return .int
  | .toUint, _ | .buffToUintLe, _ => return .uint
  | .intToAscii, _ => return .atom "string-ascii"
  | .intToUtf8, _ => return .atom "string-utf8"
  | .stringToInt, _ => return .opt .int
  | .stringToUint, _ => return .opt .uint
  | .toConsensus, _ => return .opt .buff
  | .append, [.list t, x] => return .list (← Ty.merge t x)
  | .concat, _ => Ty.mergeAll ts
  | .asMaxLen, _ | .slice, _ => return .opt first
  | .elementAt, _ => return .opt first.item
  | .indexOf, [s, x] => do discard (compared [s.item, x]); return .opt .uint
  | .replaceAt, [s, _, x] => do discard (Ty.merge s.item x); return .opt s
  | .sha256, _ | .sha512, _ | .sha512t256, _ | .hash160, _ | .keccak256, _ | .sized _, _ => return .buff
  | .toAscii, _ => return .resp (.atom "string-ascii") .uint
  | .fromConsensus t, _ => return .opt t.ty
  | .k1Recover, _ | .k1Decompress, _ => return .resp .buff .uint
  | .aContract, _ => return .principal
  | .k1Verify, _ | .r1Verify _, _ | .edVerify, _ | .signed _, _ | .merkleProof, _ => return .bool
  | .bitcoinOutput, _ => return .resp (.tuple [("amount", .uint), ("script", .buff), ("txid", .buff)]) .uint
  | .isStandard _, _ => return .bool
  | .principalOf _, _ => return .resp .principal .uint
  | .destruct _, _ =>
    let t := .tuple [("hash-bytes", .buff), ("name", .opt (.atom "string-ascii")), ("version", .buff)]
    return .resp t t
  | .construct _, _ => return .resp .principal (.tuple [("error_code", .uint), ("value", .opt .principal)])
  | .refused, _ => return .never
  | _, _ => return first

/-- The type of a built-in's result, in a contract with these declarations. -/
def op (d : Decls) (o : Op) (ts : List Ty) : M Ty := do
  let looksInside := match o with
    | .get _ | .merge | .defaultTo | .mkSome | .mkOk | .mkErr | .unwrapPanic | .unwrapErrPanic | .isSome | .isNone | .isOk | .isErr => false
    | _ => true
  if looksInside then for t in ts do discard (Ty.merge .never t)
  -- a run that needs an argument it never gets doesn't come here
  if ts.contains .never then return .never
  let first := ts.headD .any
  let declared {α} (l : List (String × α)) (what n : String) : M α := match l.lookup n with
    | some t => return t
    | none => throw s!"{what} {n} is not defined"
  match o, ts with
  | .pure p, _ => pureOp p ts
  | .add, _ | .sub, _ | .mul, _ | .div, _ | .mod, _ | .pow, _ | .print, _ => return first
  | .lt, _ | .le, _ | .gt, _ | .ge, _ | .not, _ | .isSome, _ | .isNone, _ | .isOk, _ | .isErr, _ => return .bool
  | .isEq, _ => do discard (compared ts); return .bool
  | .mkSome, _ => return .opt first
  | .mkOk, _ => return .resp first .never
  | .mkErr, _ => return .resp .never first
  | .defaultTo, [x, .opt t] => Ty.join x t
  | .unwrapPanic, [.opt t] | .unwrapPanic, [.resp t _] | .unwrapErrPanic, [.resp _ t] => return t
  | .get f, [.tuple fs] | .get f, [.mixed fs] => return (fs.lookup f).getD .any
  | .get f, [.opt (.tuple fs)] | .get f, [.opt (.mixed fs)] => return .opt ((fs.lookup f).getD .any)
  | .get _, [.opt .never] => return .opt .never
  | .merge, [.mixed a, .tuple b] => return .mixed (b ++ a.filter fun (n, _) => (b.lookup n).isNone)
  | .merge, [.mixed a, b] | .merge, [b, .mixed a] => Ty.merge (.mixed a) b
  | .merge, [.tuple a, .tuple b] =>
    let names := (mergeFields (a.map fun (n, _) => (n, .none)) (b.map fun (n, _) => (n, .none))).map (·.1)
    return .tuple (names.map fun n => (n, ((b.lookup n).orElse fun _ => a.lookup n).getD .any))
  | .mkList, _ => return .list (← Ty.mergeAll ts)
  | .len, _ | .buffToUint, _ | .ftBalance _, _ | .ftSupply _, _ | .stxBalance, _ | .blockTime, _ | .stacksHeight, _
  | .burnHeight, _ | .tenureHeight, _ => return .uint
  | .varGet n, _ => return (← declared d.vars "data variable" n).ty
  | .varSet n _, _ => do discard (Ty.merge (← declared d.vars "data variable" n).ty first); return .bool
  | .mapGet n _, _ => do
    let (k, v) ← declared d.maps "map" n
    discard (Ty.merge k.ty first); return .opt v.ty
  | .mapSet n .., [a, b] | .mapInsert n .., [a, b] => do
    let (k, v) ← declared d.maps "map" n
    discard (Ty.merge k.ty a); discard (Ty.merge v.ty b); return .bool
  | .mapDelete n _, _ => do discard (Ty.merge (← declared d.maps "map" n).1.ty first); return .bool
  | .nftMint n _, _ | .nftTransfer n _, _ | .nftBurn n _, _ => do
    discard (Ty.merge (← declared d.nfts "token" n).ty first); return .resp .bool .uint
  | .ftTransfer _, _ | .ftMint .., _ | .ftBurn _, _ | .stxTransfer, _
  | .stxBurn, _ => return .resp .bool .uint
  | .nftOwner n _, _ => do discard (Ty.merge (← declared d.nfts "token" n).ty first); return .opt .principal
  | .blockInfo i _, _ => return .opt (match i with
    | .time | .tenureTime | .spendWinner | .spendTotal | .reward => .uint
    | .headerHash | .idHeaderHash | .vrfSeed | .burnHash => .buff
    | .miner => .principal)
  | .burnHeader, _ => return .opt .buff
  | .burnPox, _ => return .opt (.tuple [("addrs", .list (.tuple [("hashbytes", .buff), ("version", .buff)])), ("payout", .uint)])
  | .contractHash, _ => return .resp .buff .uint
  | .stxAccount, _ => return .tuple [("locked", .uint), ("unlock-height", .uint), ("unlocked", .uint)]
  | .stxSupply, _ => return .uint
  | .sponsor, _ => return .opt .principal
  | .txSender, _ | .contractCaller, _ | .currentContract, _ => return .principal
  | _, _ => return .any

/-- The parameters and result that a trait gives a function, if the world has the contract that defines the trait. -/
def signature (w : World) (c : Contract) (t : TraitId) (f : String) : Option (List Ty × Ty) := do
  let d ← if t.1 = c.id then some c else w.contract t.1
  let (ps, r) ← (← d.decls.traits.lookup t.2).lookup f
  return (ps.map Shape.ty, r.ty)

variable (w : World)

mutual
/-- The type of an expression in contract `c`. -/
partial def expr (c : Contract) (env : List (String × Ty)) : Expr → M Ty
  | .lit v => v.ty
  | .var n => return (env.lookup n).getD .any
  | .let1 "contract-of#" e (.var "contract-of#") => do discard (expr c env e); return .principal
  | .let1 n e b => do expr c ((n, ← expr c env e) :: env) b
  | .seq e b => do discard (expr c env e); expr c env b
  | .ite k a b => do discard (expr c env k); Ty.join (← expr c env a) (← expr c env b)
  | .ret e => do early (← expr c env e); return .never
  | .op (.varGet n) [] => match c.decls.vars.lookup n, c.init.lookup (some n) with
    -- a constant that is set at deployment, from what comes before it
    | none, some e => expr { c with init := c.init.takeWhile (·.1 != some n) } [] e
    | _, _ => op c.decls (.varGet n) []
  | .op o es => do op c.decls o (← es.mapM (expr c env))
  | .tuple ns es => do
    let ts ← es.mapM (expr c env)
    let names := (mkFields ns (ts.map fun _ => .none)).map (·.1)
    return .tuple (names.map fun n => (n, ((ns.zip ts).lookup n).getD .any))
  | .tryE e => do match ← expr c env e with
    | .opt t => early (.opt .never); return t
    | .resp a b => early (.resp .never b); return a
    | .never => return .never
    | _ => return .any
  | .unwrapE e o => do
    let t ← expr c env e
    early (← expr c env o)
    return match t with | .opt t | .resp t _ => t | .never => .never | _ => .any
  | .unwrapErrE e o => do
    let t ← expr c env e
    early (← expr c env o)
    return match t with | .resp _ t => t | .never => .never | _ => .any
  | .matchOpt e n a b => do
    let t := match ← expr c env e with | .opt t => t | .never => .never | _ => .any
    Ty.join (← expr c ((n, t) :: env) a) (← expr c env b)
  | .matchRes e n a m b => do
    let (t, u) := match ← expr c env e with | .resp t u => (t, u) | .never => (.never, .never) | _ => (.any, .any)
    Ty.join (← expr c ((n, t) :: env) a) (← expr c ((m, u) :: env) b)
  | .call f es => do call c f (← es.mapM (expr c env))
  | .callContract p f es => do
    let ts ← es.mapM (expr c env)
    match w.find? (·.id = p) with
    | some c' => call c' f ts
    | none => return .never
  | .callTrait x _ f es => do
    let ts ← es.mapM (expr c env)
    let some (.trait (some n)) := env.lookup x | throw s!"can't tell which trait {x} stands for"
    let key := ((← get).at_, x)
    if ((← get).traits.lookup key).any (· != n) then throw s!"{x} stands for several traits. Use another name for each"
    modify fun g => { g with traits := (key, n) :: g.traits }
    if let some (ps, t) := signature w c n f then
      discard ((ps.zip ts).mapM fun (p, t) => do Ty.merge p t)
      return t
    -- The contract that defines the trait isn't in the world. The model can only go on with a function that is.
    let mut all := []
    for c' in w do
      -- a contract can't call itself through a trait
      if c'.id = c.id then continue
      if let some fd := lookup c'.fns f then
        if fd.kind != .priv && fd.params.length == ts.length then all := (← call c' f ts) :: all
    Ty.mergeAll all
  | .restrict o ks es b => do discard (expr c env o); expr c env (.asContract ks es b)
  | .asContract _ es b => do
    for e in es do discard (Ty.merge .never (← expr c env e))
    return .resp (← expr c env b) .uint
  | .asSelf b => expr c env b
  | .fold f l i => do
    let t := (← expr c env l).item
    let i ← expr c env i
    Ty.merge i (← call c f [t, i])
  | .map f ls => do return .list (← Ty.merge .never (← call c f ((← ls.mapM (expr c env)).map Ty.item)))
  | .filter f l => do
    let t ← expr c env l
    discard (call c f [t.item])
    return t

/-- The type that a function returns. One that the source defines has declared types for its parameters, and is looked into
once; the others are built-ins given to `map`, `fold` or `filter`. -/
partial def call (c : Contract) (f : String) (args : List Ty) : M Ty := do
  let some fd := lookup c.fns f | return .any
  let look (ts : List Ty) : M Ty := do
    let outer ← get
    modify ({ · with returns := .never, at_ := (c.id, f) })
    let t ← expr c (fd.params.zip ts) fd.body
    -- The VM leaves a result alone, except that a call through a trait refuses one without the type that the trait says. The model doesn't
    -- check that, so what may be called in this way needs one type.
    let named := fd.kind != .priv && (c :: w).any (·.decls.traits.any (·.2.any (·.1 = f)))
    let t ← (if named then Ty.merge else Ty.join) t (← get).returns
    modify ({ · with returns := outer.returns, at_ := outer.at_ })
    return t
  if fd.types.length != fd.params.length then look args else do
    let ts := fd.types.map Shape.ty
    discard ((ts.zip args).mapM fun (t, a) => do Ty.merge t a)
    if let some t := (← get).fns.lookup (c.id, f) then return t
    if (← get).busy.contains (c.id, f) then
      throw s!"{f} may call itself through a trait. Add the contract that defines the trait to the world"
    modify fun g => { g with busy := (c.id, f) :: g.busy }
    let t ← look ts
    modify fun g => { g with busy := g.busy.drop 1, fns := ((c.id, f), t) :: g.fns }
    return t
end

/-- Does it hold a principal or a tuple? Only those were read from bytes otherwise in earlier epochs. -/
def readOtherwise : Shape → Bool
  | .principal | .field .. | .nil => true
  | .opt t | .list _ t => readOtherwise t
  | .resp a b => readOtherwise a || readOtherwise b
  | _ => false

/-- Does deploying `c` run something that worked otherwise in an earlier epoch, when `c` may have been deployed? `map` over several
sequences stopped too early if one was empty, `at-block` worked, and `from-consensus-buff?` accepted other fields and longer names. -/
partial def hasChanged (c : Contract) (seen : List (Principal × String)) : Expr → Bool
  | .lit _ | .var _ => false
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b => hasChanged c seen a || hasChanged c seen b
  | .ite a b d | .matchOpt a _ b d | .matchRes a _ b _ d => hasChanged c seen a || hasChanged c seen b || hasChanged c seen d
  | .ret e | .tryE e | .asSelf e => hasChanged c seen e
  | .op (.pure .refused) _ => true
  | .op (.pure (.fromConsensus t)) es => readOtherwise t || es.any (hasChanged c seen)
  | .op _ es | .tuple _ es => es.any (hasChanged c seen)
  | .call f es => es.any (hasChanged c seen) || inside c f
  | .callContract p f es => es.any (hasChanged c seen) || (match w.find? (·.id = p) with | some c' => inside c' f | none => false)
  -- in earlier epochs a contract couldn't use a trait of its own yet
  | .callTrait _ t f es => t.1 = c.id || es.any (hasChanged c seen) || w.any fun c' => inside c' f
  | .asContract _ es b => es.any (hasChanged c seen) || hasChanged c seen b
  | .restrict o _ es b => hasChanged c seen o || es.any (hasChanged c seen) || hasChanged c seen b
  | .fold f a b => hasChanged c seen a || hasChanged c seen b || inside c f
  | .map f ls => 1 < ls.length || ls.any (hasChanged c seen) || inside c f
  | .filter f l => hasChanged c seen l || inside c f
where inside (c' : Contract) (f : String) : Bool :=
  !seen.contains (c'.id, f) && match lookup c'.fns f with
    | some fd => hasChanged c' ((c'.id, f) :: seen) fd.body
    | none => false

def onDeploy (c : Contract) (e : Expr) : Except String Unit :=
  if hasChanged w c [] e then throw "at deployment, map over several sequences, at-block, and from-consensus-buff? for principals and tuples aren't modelled" else pure ()

end Check

/-- Check a contract, given the world it calls into. The model has no answer for a call that leaves the world, so neither has this. -/
def Contract.found (w : World) (c : Contract) : Except String Check.Found := do
  let go : Check.M Unit := do
    for (f, fd) in c.fns do
      let named (e : String) := s!"{f}: {e}"
      if fd.types.length == fd.params.length then discard (fun s => (Check.call w c f (fd.params.map fun _ => .never) s).mapError named)
    for (n, e) in c.init do
      Check.onDeploy w c e
      let t ← Check.expr w c [] e
      if let some declared := n.bind (List.lookup · c.decls.vars) then discard (Ty.merge declared.ty t)
  return (← go.run { at_ := (c.id, "") }).2

def Contract.check (w : World) (c : Contract) : Except String Unit := discard (c.found w)

/-! ## Which trait -/

/-- Say of each call through a trait which one that is. The parser doesn't know it, since that takes the types of variables. -/
partial def Expr.withTraits (trait : String → Except String TraitId) (e : Expr) : Except String Expr := do
  let go := withTraits trait
  match e with
  | .lit _ | .var _ => return e
  | .let1 n a b => return .let1 n (← go a) (← go b)
  | .seq a b => return .seq (← go a) (← go b)
  | .ite a b c => return .ite (← go a) (← go b) (← go c)
  | .ret a => return .ret (← go a)
  | .op o es => return .op o (← es.mapM go)
  | .tuple ns es => return .tuple ns (← es.mapM go)
  | .tryE a => return .tryE (← go a)
  | .unwrapE a b => return .unwrapE (← go a) (← go b)
  | .unwrapErrE a b => return .unwrapErrE (← go a) (← go b)
  | .matchOpt a n b c => return .matchOpt (← go a) n (← go b) (← go c)
  | .matchRes a n b m c => return .matchRes (← go a) n (← go b) m (← go c)
  | .call f es => return .call f (← es.mapM go)
  | .callContract p f es => return .callContract p f (← es.mapM go)
  | .callTrait x _ f es => return .callTrait x (← trait x) f (← es.mapM go)
  | .asContract ks es b => return .asContract ks (← es.mapM go) (← go b)
  | .restrict o ks es b => return .restrict (← go o) ks (← es.mapM go) (← go b)
  | .asSelf b => return .asSelf (← go b)
  | .fold f a b => return .fold f (← go a) (← go b)
  | .map f es => return .map f (← es.mapM go)
  | .filter f a => return .filter f (← go a)

def Contract.withTraits (c : Contract) (found : Check.Found) : Except String Contract := do
  let trait (f x : String) := match found.traits.lookup ((c.id, f), x) with
    | some t => .ok t
    | none => .error s!"{f}: can't tell which trait {x} stands for"
  let fns ← c.fns.mapM fun (f, fd) => return (f, { fd with body := ← fd.body.withTraits (trait f) })
  let init ← c.init.mapM fun (n, e) => return (n, ← e.withTraits (trait ""))
  return { c with fns, init }

end Clarity
