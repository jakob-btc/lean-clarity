import Clarity.Parse

/-!
# Which branches and outcomes a replay reached

Each contract is rewritten so that every condition, every value taken apart, every built-in and every
`as-contract?` first passes through a handler that notes its outcome. The model itself is not changed,
and the replay checks that a rewritten contract gives the same results as the original.
-/
namespace Clarity.Coverage

/-- What a noted expression is: a value that decides a branch, or a built-in to run. -/
inductive Kind where
  | see (form : String)
  | op (o : Op)
deriving Repr, Inhabited

structure Site where
  contract : Principal
  fn : String
  kind : Kind
  /-- The expression in short, to find it in the source. -/
  text : String
deriving Repr, Inhabited

partial def brief : Expr → String
  | .lit (.uint n) => s!"u{n}"
  | .lit (.bool b) => toString b
  | .lit (.ascii s) => s.quote
  | .lit (.principal (.contract _ n)) => s!".{n}"
  | .lit _ => "…"
  | .var n => n
  | .op (.get f) es => s!"(get {f}{args es})"
  | .op (.varGet n) _ => s!"(var-get {n})"
  | .op (.mapGet n _) es => s!"(map-get? {n}{args es})"
  | .op o es => s!"({((reprStr o).replace "Clarity.Op." "")}{args es})"
  | .call f es => s!"({f}{args es})"
  | .callContract (.contract _ c) f es => s!"({c} {f}{args es})"
  | .callTrait x _ f es => s!"({x} {f}{args es})"
  | .tryE e => s!"(try! {brief e})"
  | .ite c t e => s!"(if {brief c} {brief t} {brief e})"
  | .fold f _ _ => s!"(fold {f} …)"
  | _ => "…"
where args (es : List Expr) : String := String.join (es.map fun e => " " ++ brief e)

abbrev M := StateM (Array Site)

partial def note (c : Principal) (fn : String) (k : Kind) (e : Expr) (args : List Expr) : M Expr := do
  let sites ← get
  set (sites.push ⟨c, fn, k, brief e⟩)
  return .call s!"%{sites.size}" args

partial def rewrite (c : Principal) (fn : String) (e : Expr) : M Expr := do
  let go := rewrite c fn
  let see (form : String) (e : Expr) : M Expr := do
    let e' ← go e
    note c fn (.see form) e [e']
  match e with
  | .lit _ | .var _ => return e
  | .let1 n e b => return .let1 n (← go e) (← go b)
  | .seq e b => return .seq (← go e) (← go b)
  | .ite k t f => return .ite (← see "if" k) (← go t) (← go f)
  | .ret e => return .ret (← go e)
  | .op o es => do
    let es ← es.mapM go
    note c fn (.op o) e es
  | .tuple ns es => return .tuple ns (← es.mapM go)
  | .tryE e => return .tryE (← see "try!" e)
  | .unwrapE e o => return .unwrapE (← see "unwrap!" e) (← go o)
  | .unwrapErrE e o => return .unwrapErrE (← see "unwrap-err!" e) (← go o)
  | .matchOpt e n a b => return .matchOpt (← see "match" e) n (← go a) (← go b)
  | .matchRes e n a m b => return .matchRes (← see "match" e) n (← go a) m (← go b)
  | .call f es => return .call f (← es.mapM go)
  | .callContract p f es => return .callContract p f (← es.mapM go)
  | .callTrait x t f es => return .callTrait x t f (← es.mapM go)
  | .asContract ks es b => do
    let e' := Expr.asContract ks (← es.mapM go) (← go b)
    note c fn (.see "as-contract?") e [e']
  | .restrict o ks es b => do
    let e' := Expr.restrict (← go o) ks (← es.mapM go) (← go b)
    note c fn (.see "restrict-assets?") e [e']
  | .asSelf b => return .asSelf (← go b)
  | .fold f l i => return .fold f (← go l) (← go i)
  | .map f ls => return .map f (← ls.mapM go)
  | .filter f l => return .filter f (← go l)

def rewriteContract (k : Contract) : M Contract := do
  return { k with fns := ← k.fns.mapM fun (n, f) => do return (n, { f with body := ← rewrite k.id n f.body }) }

def valueClass : Value → String
  | .bool b => toString b
  | .ok _ => "ok"
  | .err _ => "err"
  | .some _ => "some"
  | .none => "none"
  | _ => "value"

def typeName : Value → String
  | .uint _ => "uint" | .int _ => "int" | .bool _ => "bool" | .principal _ => "principal" | .buff _ => "buffer"
  | .ascii _ => "ascii" | .utf8 _ => "utf8" | .none | .some _ => "optional" | .ok _ | .err _ => "response"
  | .tuple _ => "tuple" | .list _ => "list"

/-- Every outcome of the built-ins that work on several types, by the type of their first argument. -/
def typedOutcomes : List (String × List String) :=
  let of (types outs : List String) := types.flatMap fun t => outs.map fun o => s!"{t} {o}"
  let numbers := ["uint", "int"]
  let strings := ["ascii", "utf8"]
  let sequences := ["list", "buffer"] ++ strings
  let compare := of (numbers ++ ["buffer"] ++ strings) ["true", "false"]
  let optional := of sequences ["some", "none"]
  let hash := of ["buffer", "uint", "int"] ["value"]
  [("add", of numbers ["value", "overflow"]), ("sub", of numbers ["value", "underflow"]), ("mul", of numbers ["value", "overflow"]),
   ("div", of numbers ["value", "division by zero"]), ("mod", of numbers ["value", "division by zero"]),
   ("pow", of numbers ["value", "overflow", "no answer"]), ("lt", compare), ("le", compare), ("gt", compare), ("ge", compare),
   ("len", of sequences ["value"]), ("toInt", ["uint value", "uint overflow"]), ("toUint", ["int value", "int underflow"]),
   ("bitAnd", of numbers ["value"]), ("bitOr", of numbers ["value"]), ("bitXor", of numbers ["value"]), ("bitNot", of numbers ["value"]),
   ("shiftLeft", of numbers ["value"]), ("shiftRight", of numbers ["value"]), ("sqrti", ["uint value", "int value", "int no answer"]),
   ("log2", of numbers ["value", "no answer"]), ("intToAscii", of numbers ["value"]), ("intToUtf8", of numbers ["value"]),
   ("stringToInt", of strings ["some", "none"]), ("stringToUint", of strings ["some", "none"]), ("buffToUint", ["buffer value"]),
   ("buffToUintLe", ["buffer value"]), ("buffToIntBe", ["buffer value"]), ("buffToIntLe", ["buffer value"]),
   ("toConsensus", of (numbers ++ ["bool", "principal", "optional", "response", "tuple"] ++ sequences) ["some"]),
   ("append", ["list value"]), ("concat", of sequences ["value"]), ("asMaxLen", optional), ("elementAt", optional),
   ("indexOf", optional), ("slice", optional), ("replaceAt", optional ++ of ["buffer", "ascii", "utf8"] ["failed check"]),
   ("toAscii", of (numbers ++ ["bool", "principal", "buffer", "utf8"]) ["ok"] ++ ["utf8 err"]),
   ("sha256", hash), ("sha512", hash), ("sha512t256", hash), ("hash160", hash), ("keccak256", hash)]

/-- A built-in's constructor name. -/
def opName (o : Op) : String :=
  let name (s : String) := ((((s.split Char.isWhitespace).toList.headD "").toString.splitOn ".").getLastD s)
  match o with
  | .pure p => name (reprStr p)
  | .blockInfo i _ => s!"blockInfo {name (reprStr i)}"
  | o => name (reprStr o)

/-- The outcome of a built-in. Token errors keep their code, and those that take an optional say which it was. -/
def opClass (o : Op) (args : List Value) (out : Out Value) : String :=
  let outcome := match out with
  | .ok v _ => match o, args, v with
    | .defaultTo, [_, x], _ => valueClass x
    | .get _, [x], _ => valueClass x
    | .unwrapPanic, [x], _ => valueClass x
    | .ftTransfer _, _, .err (.uint n) | .ftMint .., _, .err (.uint n) | .ftBurn _, _, .err (.uint n)
    | .nftTransfer .., _, .err (.uint n) | .nftMint .., _, .err (.uint n) | .nftBurn .., _, .err (.uint n)
    | .stxTransfer, _, .err (.uint n) | .stxBurn, _, .err (.uint n) | .contractHash, _, .err (.uint n)
    | .pure .k1Recover, _, .err (.uint n) | .pure .bitcoinOutput, _, .err (.uint n)
    | .pure (.construct _), _, .err (.tuple (("error_code", .uint n) :: _)) => s!"err {n}"
    | .mkSome, _, _ | .mkOk, _, _ | .mkErr, _, _ | .varGet _, _, _ | .varSet .., _, _ | .mapSet .., _, _ | .print, _, _
    | .unwrapErrPanic, _, _ => "value"
    | _, _, _ => valueClass v
  | .abort .overflow _ => "overflow"
  | .abort .underflow _ => "underflow"
  | .abort .divByZero _ => "division by zero"
  | .abort .arithmetic _ => "no answer"
  | .abort .supply _ => "over the maximum"
  | .abort .check _ => "failed check"
  | .abort .badName _ => "bad name"
  | .abort .unwrapPanic _ => match args with
    | [x] => s!"panic on {valueClass x}"
    | _ => "panic"
  | .ret _ _ => "return"
  | .stuck _ => "stuck"
  match typedOutcomes.lookup (opName o), args with
  | some _, v :: _ => s!"{typeName v} {outcome}"
  | _, _ => outcome

/-- Every outcome a built-in can have, by name. -/
def opOutcomes : List (String × List String) :=
  let twoWay := ["true", "false"]
  typedOutcomes ++
  [("not", twoWay), ("isEq", twoWay),
   ("isSome", twoWay), ("isNone", twoWay), ("isOk", twoWay), ("isErr", twoWay),
   ("mkSome", ["value"]), ("mkOk", ["value"]), ("mkErr", ["value"]), ("mkList", ["value"]),
   ("merge", ["value"]), ("print", ["value"]), ("get", ["value", "some", "none"]), ("defaultTo", ["some", "none"]),
   ("unwrapPanic", ["some", "ok", "panic on none", "panic on err"]), ("unwrapErrPanic", ["value", "panic on ok"]),
   ("varGet", ["value"]), ("varSet", ["value", "failed check"]), ("mapGet", ["some", "none", "failed check"]), ("mapSet", ["value", "failed check"]),
   ("mapInsert", twoWay ++ ["failed check"]), ("mapDelete", twoWay ++ ["failed check"]), ("ftBalance", ["value"]), ("ftSupply", ["value"]),
   ("ftTransfer", ["ok", "err 1", "err 2", "err 3", "overflow"]), ("ftMint", ["ok", "err 1", "overflow", "over the maximum"]),
   ("ftBurn", ["ok", "err 1", "underflow", "overflow"]),
   ("nftOwner", ["some", "none", "failed check"]), ("nftMint", ["ok", "err 1", "failed check"]),
   ("nftTransfer", ["ok", "err 1", "err 2", "err 3", "failed check"]),
   ("nftBurn", ["ok", "err 1", "err 3", "failed check"]), ("stxBalance", ["value"]),
   ("stxTransfer", ["ok", "err 1", "err 2", "err 3", "err 4", "overflow"]), ("stxBurn", ["ok", "err 1", "err 3", "err 4"]),
   ("txSender", ["value"]), ("contractCaller", ["value"]), ("currentContract", ["value"]), ("blockTime", ["value"]),
   ("stacksHeight", ["value"]), ("burnHeight", ["value"]), ("tenureHeight", ["value"]), ("isStandard", twoWay),
   ("fromConsensus", ["some", "none"]), ("sized", ["value", "failed check"]), ("aContract", ["value", "failed check"]), ("tokenName", ["value", "bad name"]), ("signed", twoWay), ("k1Verify", twoWay), ("r1Verify", twoWay),
   ("edVerify", twoWay ++ ["failed check"]), ("k1Recover", ["ok", "err 1", "err 2"]), ("k1Decompress", ["ok", "err", "failed check"]),
   ("merkleProof", twoWay ++ ["failed check"]), ("bitcoinOutput", ["ok", "err 1", "err 2", "err 3"]),
   ("principalOf", ["ok", "err", "failed check"]), ("destruct", ["ok", "err"]), ("construct", ["ok", "err 0", "err 1", "err 2"]), ("refused", ["failed check"]),
   ("burnHeader", ["some", "none"]), ("burnPox", ["some", "none"]), ("contractHash", ["ok", "err 1", "err 2"]), ("stxAccount", ["value"]),
   ("stxSupply", ["value"]), ("sponsor", ["some", "none"])] ++
  ["time", "headerHash", "idHeaderHash", "tenureTime", "vrfSeed", "burnHash", "miner", "spendWinner", "spendTotal", "reward"].map fun i =>
    (s!"blockInfo {i}", ["some", "none"])

initialize hits : IO.Ref (Std.HashMap Nat (List String)) ← IO.mkRef {}

unsafe def hitImpl {α : Type} (site : Nat) (what : String) (x : Unit → α) : α :=
  unsafeBaseIO do
    hits.modify fun m =>
      let old := m.getD site []
      if old.contains what then m else m.insert site (what :: old)
    return x ()

/-- Returns `x ()`, and notes in the compiled program that `site` had outcome `what`. -/
@[noinline, implemented_by hitImpl]
def hit {α : Type} (_site : Nat) (_what : String) (x : Unit → α) : α := x ()

/-- `callN`, with calls to `%n` going to the notebook. -/
def callNoted (w : World) (sites : Array Site) : Nat → Caller
  | 0 => fun _ _ _ _ _ _ => .stuck .depth
  | d + 1 => fun inter ctx p f args s =>
    if f.startsWith "%" then
      let n := ((f.drop 1).toString.toNat?).getD 0
      let kind : Option Kind := sites[n]?.map (·.kind)
      match kind, args with
      | some (.see _), [v] => hit n (valueClass v) fun _ => .ok v s
      | some (.op o), vs => let r := evalOp ctx o vs s; hit n (opClass o vs r) fun _ => r
      | _, _ => .stuck (.illTyped "note")
    else match w.find p f with
    | none => .stuck (.illTyped "no such function")
    | some fd =>
      if inter = true ∧ fd.kind = .priv then .stuck (.illTyped "private function") else
      match bindParams fd.params args with
      | none => .stuck (.illTyped "argument count")
      | some env =>
        if takes fd.types args = true then closeCall fd.kind s (eval ⟨callNoted w sites d, w.fit⟩ (callee inter ctx p) env fd.body s)
        else .abort .check s

/-- Functions that a list of functions can reach through calls to named contracts. -/
partial def reach (w : World) (todo : List (Principal × String)) (done : List (Principal × String)) :
    List (Principal × String) :=
  match todo with
  | [] => done
  | (p, f) :: rest =>
    if done.contains (p, f) then reach w rest done else
    match w.find p f with
    | none => reach w rest done
    | some fd => reach w (calls p fd.body ++ rest) ((p, f) :: done)
where
  calls (self : Principal) : Expr → List (Principal × String)
    | .lit _ | .var _ => []
    | .let1 _ e b | .seq e b => calls self e ++ calls self b
    | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => calls self a ++ calls self b ++ calls self c
    | .ret e | .tryE e => calls self e
    | .op _ es | .tuple _ es | .callTrait _ _ _ es => es.flatMap (calls self)
    | .unwrapE a b | .unwrapErrE a b => calls self a ++ calls self b
    | .call f es => (self, f) :: es.flatMap (calls self)
    | .callContract p f es => (p, f) :: es.flatMap (calls self)
    | .asContract _ es b => es.flatMap (calls self) ++ calls self b
    | .restrict o _ es b => calls self o ++ es.flatMap (calls self) ++ calls self b
    | .asSelf b => calls self b
    | .fold f l i => (self, f) :: (calls self l ++ calls self i)
    | .map f ls => (self, f) :: ls.flatMap (calls self)
    | .filter f l => (self, f) :: calls self l

end Clarity.Coverage
