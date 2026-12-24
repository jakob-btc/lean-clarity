import Lean

/-!
# Clarity values and core syntax

The core language is what the parser produces. Names are resolved, constants are replaced by their
values, and forms such as `asserts!`, `and` and `let` are rewritten to a few primitives.
Integers are unbounded here; `Clarity.Eval` checks the 128-bit range at each operation.
-/
namespace Clarity

/-- A principal. `code` is `version * 2^160 + hash160`, i.e. the decoded address. -/
inductive Principal where
  | standard (code : Nat)
  | contract (code : Nat) (name : String)
deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

inductive Value where
  | uint (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | principal (p : Principal)
  | buff (bytes : List Nat)
  | ascii (s : String)
  | utf8 (s : String)
  | none
  | some (v : Value)
  | ok (v : Value)
  | err (v : Value)
  /-- Fields are kept sorted by name, so equal tuples are equal values. -/
  | tuple (fields : List (String × Value))
  | list (items : List Value)
deriving Repr, Inhabited, Lean.ToExpr

mutual
def Value.decEq (a b : Value) : Decidable (a = b) := by
  cases a <;> cases b <;> first
    | exact .isTrue rfl
    | (refine .isFalse ?_; intro h; injection h; done)
    | (rename_i a b
       first
       | exact decidable_of_iff (a = b) (by simp; done)
       | (have := Value.decEq a b; exact decidable_of_iff (a = b) (by simp; done))
       | (have := Value.decEqFields a b; exact decidable_of_iff (a = b) (by simp; done))
       | (have := Value.decEqList a b; exact decidable_of_iff (a = b) (by simp; done)))
def Value.decEqFields : (a b : List (String × Value)) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | (n, a) :: as, (m, b) :: bs =>
    have := Value.decEq a b
    have := Value.decEqFields as bs
    decidable_of_iff (n = m ∧ a = b ∧ as = bs) (by simp [and_assoc])
  | [], _ :: _ => .isFalse nofun
  | _ :: _, [] => .isFalse nofun
def Value.decEqList : (a b : List Value) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | a :: as, b :: bs =>
    have := Value.decEq a b
    have := Value.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ => .isFalse nofun
  | _ :: _, [] => .isFalse nofun
end

instance : DecidableEq Value := Value.decEq

/-- A trait: the contract that defines it, and its name there. -/
abbrev TraitId := Principal × String

/-- A type with its lengths. -/
inductive Shape where
  | uint | int | bool | principal
  /-- A contract passed as this trait. -/
  | trait (id : TraitId)
  | buff (max : Nat)
  | ascii (max : Nat)
  | utf8 (max : Nat)
  | opt (t : Shape)
  | resp (ok err : Shape)
  | list (max : Nat) (t : Shape)
  /-- A tuple is a chain of fields, sorted by name, that ends in `nil`. -/
  | field (name : String) (t rest : Shape)
  | nil
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- Built-ins whose result depends only on their arguments, in `Clarity.Builtins`. -/
inductive PureOp where
  -- whole numbers
  | toInt | toUint | bitAnd | bitOr | bitXor | bitNot | shiftLeft | shiftRight | sqrti | log2
  -- conversions
  | intToAscii | intToUtf8 | stringToInt | stringToUint | buffToUintLe | buffToIntBe | buffToIntLe | toConsensus
  -- sequences: lists, buffers and strings
  | append | concat | asMaxLen | elementAt | indexOf | slice | replaceAt
  -- hashes
  | sha256 | sha512 | sha512t256 | hash160 | keccak256
  | toAscii | fromConsensus (t : Shape)
  -- signatures. `secp256k1-verify` and `secp256r1-verify` first look at the message (`sized`) and the signature (`signed`)
  | k1Recover | k1Verify | k1Decompress | edVerify
  /-- The VM hashed the message once more up to Clarity 4. -/
  | r1Verify (again : Bool)
  /-- The buffer itself, if it has this length. The type checker allows a shorter one, which makes the VM abort. -/
  | sized (n : Nat)
  /-- Is the signature well-formed? If not, the VM doesn't look at the key. -/
  | signed (k1 : Bool)
  /-- An allowance is for the tokens of a contract. The VM aborts for another principal, before it looks further. -/
  | aContract
  /-- An allowance names a token. The VM aborts for a text that can't be a name. -/
  | tokenName
  -- Bitcoin
  | merkleProof | bitcoinOutput
  -- principals. These depend on the network, by the versions that its addresses have
  | isStandard (versions : List Nat) | principalOf (version : Nat) | destruct (versions : List Nat) | construct (versions : List Nat)
  /-- What the VM accepts in a contract, and then refuses to run: `at-block` since epoch 3.4, and binding a reserved name. -/
  | refused
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- What a contract can ask about a past Stacks block, or about its tenure. -/
inductive BlockInfo where
  | time | headerHash | idHeaderHash
  | tenureTime | vrfSeed | burnHash | miner | spendWinner | spendTotal | reward
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- Built-ins that evaluate all their arguments, left to right, before acting. -/
inductive Op where
  | pure (o : PureOp)
  -- arithmetic on `uint` and `int`; comparison of these, buffers and strings
  | add | sub | mul | div | mod | pow | lt | le | gt | ge
  -- logic and equality
  | not | isEq
  -- options, responses, tuples, lists
  | mkSome | mkOk | mkErr | isSome | isNone | isOk | isErr | defaultTo | unwrapPanic | unwrapErrPanic
  | get (field : String) | merge | mkList | len | buffToUint
  -- storage of the current contract, with the declared types that the VM checks when it runs
  | varGet (name : String) | varSet (name : String) (type : Shape)
  | mapGet (name : String) (key : Shape) | mapSet (name : String) (key value : Shape) | mapInsert (name : String) (key value : Shape)
  | mapDelete (name : String) (key : Shape)
  -- fungible tokens of the current contract
  | ftBalance (token : String) | ftSupply (token : String)
  | ftTransfer (token : String) | ftMint (token : String) (cap : Option Nat) | ftBurn (token : String)
  -- non-fungible tokens of the current contract, with the type of their identifiers
  | nftOwner (token : String) (id : Shape) | nftMint (token : String) (id : Shape) | nftTransfer (token : String) (id : Shape)
  | nftBurn (token : String) (id : Shape)
  -- STX
  | stxBalance | stxTransfer | stxBurn
  -- context
  | txSender | contractCaller | currentContract | blockTime | stacksHeight | burnHeight | tenureHeight
  /-- About a block by its height or, in `get-block-info?`, by its tenure's. -/
  | blockInfo (i : BlockInfo) (byTenure : Bool)
  | burnHeader | burnPox | contractHash | stxAccount | stxSupply | sponsor
  -- other
  | print
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- One allowance in `as-contract?` or `restrict-assets?`. Its arguments are taken from the allowance argument list. -/
inductive Allow where
  /-- `(with-ft contract "token" amount)`: two arguments. The token may be `"*"`. -/
  | ft (token : String)
  /-- `(with-nft contract "token" ids)`: two arguments. The token may be `"*"`. -/
  | nft (token : String)
  /-- The same two with a third argument, the token's name, before the last. -/
  | ftNamed | nftNamed
  /-- `(with-stx amount)`: one argument. -/
  | stx
  /-- `(with-stacking amount)`, `(with-staking amount)`: one argument. Stacking is not modelled, so it never bites. -/
  | stacking
  /-- `(with-pox)`: no arguments. It never bites either. -/
  | pox
  /-- `(with-all-assets-unsafe)`: no arguments. -/
  | all
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

inductive Expr where
  | lit (v : Value)
  | var (name : String)
  | let1 (name : String) (e body : Expr)
  | seq (e body : Expr)
  | ite (c t e : Expr)
  /-- Return early from the enclosing function. -/
  | ret (e : Expr)
  | op (o : Op) (args : List Expr)
  /-- Fields in source order, which is also evaluation order. -/
  | tuple (names : List String) (vals : List Expr)
  | tryE (e : Expr)
  | unwrapE (e other : Expr)
  | unwrapErrE (e other : Expr)
  | matchOpt (e : Expr) (name : String) (onSome onNone : Expr)
  | matchRes (e : Expr) (okName : String) (onOk : Expr) (errName : String) (onErr : Expr)
  /-- Call a function of the current contract. -/
  | call (fn : String) (args : List Expr)
  /-- `contract-call?` to a contract named in the source. -/
  | callContract (target : Principal) (fn : String) (args : List Expr)
  /-- `contract-call?` through a contract held in a local variable, which was passed as this trait. -/
  | callTrait (var : String) (trait : TraitId) (fn : String) (args : List Expr)
  | asContract (allows : List Allow) (allowArgs : List Expr) (body : Expr)
  /-- `restrict-assets?`: the body runs as it would outside, but may move no more of `owner`'s assets than allowed. -/
  | restrict (owner : Expr) (allows : List Allow) (allowArgs : List Expr) (body : Expr)
  /-- `as-contract`, which Clarity had before version 4: the contract acts as itself, without limits. -/
  | asSelf (body : Expr)
  /-- These three take a private or read-only function, and any sequence: a list, a buffer or a string. -/
  | fold (fn : String) (seq init : Expr)
  | map (fn : String) (seqs : List Expr)
  | filter (fn : String) (seq : Expr)
deriving Repr, Inhabited, Lean.ToExpr

inductive FnKind where
  | priv | pub | readOnly
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

structure FnDef where
  kind : FnKind
  params : List String
  /-- The declared types of the parameters. A built-in given to `map`, `fold` or `filter` has none. -/
  types : List Shape
  body : Expr
deriving Repr, Inhabited, Lean.ToExpr

/-- A type, as far as the loader's check needs it: without lengths, but with the fields of every tuple. -/
inductive Ty where
  /-- Not known. It goes with no other type. -/
  | any
  /-- The type of nothing: of `none`'s content, an empty list's items, or an expression that never
  has a value, also because the model has no answer there. -/
  | never
  /-- `uint`, `int`, `bool`, `principal`, `buff`, `string-ascii` or `string-utf8`. -/
  | atom (name : String)
  /-- A contract passed as a trait, or as one of several. -/
  | trait (id : Option TraitId)
  | opt (t : Ty)
  | resp (ok err : Ty)
  | tuple (fields : List (String × Ty))
  /-- One of several tuples with different fields. These are the fields that all of them have. -/
  | mixed (common : List (String × Ty))
  | list (t : Ty)
deriving Repr, Inhabited, BEq, Lean.ToExpr

/-- What a contract declares about types. -/
structure Decls where
  vars : List (String × Shape) := []
  /-- Key and value. -/
  maps : List (String × Shape × Shape) := []
  /-- The identifiers of its non-fungible tokens. -/
  nfts : List (String × Shape) := []
  /-- The traits it defines: the parameters and result of each function. -/
  traits : List (String × List (String × List Shape × Shape)) := []
  /-- The traits it says it implements, with `impl-trait`. -/
  impls : List TraitId := []
deriving Repr, Inhabited, Lean.ToExpr

structure Contract where
  id : Principal
  fns : List (String × FnDef)
  /-- What deployment evaluates, in the VM's order: a data variable's initial value, with its name, or an
  expression at the top level, without one. -/
  init : List (Option String × Expr)
  /-- Of these, a run depends on the traits, for a call through one, and a deployment on the types of data variables. -/
  decls : Decls := {}
deriving Repr, Inhabited

abbrev World := List Contract

def lookup {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (m, a) :: rest, n => if n = m then some a else lookup rest n

def World.find (w : World) (p : Principal) (fn : String) : Option FnDef :=
  match w with
  | [] => none
  | c :: rest => if p = c.id then lookup c.fns fn else World.find rest p fn

def World.contract (w : World) (p : Principal) : Option Contract :=
  match w with
  | [] => none
  | c :: rest => if p = c.id then some c else World.contract rest p

/-! ## Calls through a trait -/

/-- Does this type hold every value of the other? -/
def Shape.takes : Shape → Shape → Bool
  | .buff m, .buff n | .ascii m, .ascii n | .utf8 m, .utf8 n => decide (n ≤ m)
  | .opt a, .opt b => a.takes b
  | .resp a b, .resp c d => a.takes c && b.takes d
  | .list m a, .list n b => decide (n = 0) || decide (n ≤ m) && a.takes b
  | .field n a r, .field m b q => decide (n = m) && a.takes b && r.takes q
  | a, b => decide (a = b)

def Shape.takesAll : List Shape → List Shape → Bool
  | [], [] => true
  | a :: as, b :: bs => a.takes b && takesAll as bs
  | _, _ => false

mutual
/-- Is this a value of the type? The model doesn't know as which trait a contract was passed, so any contract will do for one. -/
def Shape.holds : Shape → Value → Bool
  | .uint, .uint _ | .int, .int _ | .bool, .bool _ | .principal, .principal _ => true
  | .trait _, .principal (.contract ..) => true
  | .buff n, .buff b => decide (b.length ≤ n)
  | .ascii n, .ascii s => decide (s.length ≤ n)
  | .utf8 n, .utf8 s => decide (s.length ≤ n)
  | .opt _, .none => true
  | .opt t, .some v => t.holds v
  | .resp t _, .ok v => t.holds v
  | .resp _ t, .err v => t.holds v
  | .list n t, .list vs => decide (vs.length ≤ n) && t.holdsAll vs
  | t, .tuple fs => t.holdsFields fs
  | _, _ => false
def Shape.holdsAll (t : Shape) : List Value → Bool
  | [] => true
  | v :: vs => t.holds v && t.holdsAll vs
def Shape.holdsFields : Shape → List (String × Value) → Bool
  | .nil, [] => true
  | .field n t rest, (m, v) :: fs => decide (n = m) && t.holds v && rest.holdsFields fs
  | _, _ => false
end

/-- What the VM finds when it looks whether a contract's function fits a trait. -/
inductive Fit where
  /-- The contract says so with `impl-trait`, which was checked when it was deployed. -/
  | declared
  /-- Its parameters do, and the result has to be of this type. -/
  | fits (result : Shape)
  /-- It doesn't, or the contract has no such public function. The VM aborts. -/
  | differs
  /-- The world lacks the contract, its types, or the contract that defines the trait. -/
  | unknown
deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

def World.fit (w : World) (t : TraitId) (p : Principal) (f : String) : Fit :=
  match w.contract p with
  | none => .unknown
  | some c =>
    if t ∈ c.decls.impls then .declared else
    match w.contract t.1 with
    | none => .unknown
    | some d =>
      match (lookup d.decls.traits t.2).bind (lookup · f), lookup c.fns f with
      | some (asked, result), some fd =>
        if fd.kind = .priv then .differs else
        if Shape.takesAll fd.types asked = true then .fits result else .differs
      | _, _ => .differs

/-! ## Do contracts use their storage as declared? -/

mutual
/-- `q` holds for every built-in in the expression. -/
def Expr.all (q : Op → Bool) : Expr → Bool
  | .lit _ | .var _ => true
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => a.all q && b.all q
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => a.all q && b.all q && c.all q
  | .ret a | .tryE a | .asSelf a | .filter _ a => a.all q
  | .op o es => q o && allArgs q es
  | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => allArgs q es
  | .asContract _ es b => allArgs q es && b.all q
  | .restrict o _ es b => o.all q && allArgs q es && b.all q
def allArgs (q : Op → Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.all q && allArgs q es
end

/-- `q` holds for every built-in that a function of the world uses, given the contract it is in. -/
def World.allOps (w : World) (q : Principal → Op → Bool) : Bool := w.all fun c => c.fns.all fun f => f.2.body.all (q c.id)

def World.varType (w : World) (p : Principal) (n : String) : Option Shape := (w.contract p).bind (lookup ·.decls.vars n)
/-- Of the keys and of the values. -/
def World.mapType (w : World) (p : Principal) (n : String) : Option (Shape × Shape) := (w.contract p).bind (lookup ·.decls.maps n)
def World.nftType (w : World) (p : Principal) (n : String) : Option Shape := (w.contract p).bind (lookup ·.decls.nfts n)

/-- Does contract `p` use its storage with the types it declared? -/
def World.opAsDeclared (w : World) (p : Principal) : Op → Bool
  | .varSet n t => decide (w.varType p n = some t)
  | .mapSet n k v | .mapInsert n k v => decide (w.mapType p n = some (k, v))
  | .nftMint n t | .nftTransfer n t => decide (w.nftType p n = some t)
  | _ => true

/-- Every contract uses its storage as declared, deployment sets every data variable, and no two contracts have the same address and
name. The parser and `clarity_world` see to all three. -/
def World.asDeclared (w : World) : Bool :=
  w.allOps w.opAsDeclared && decide (w.map (·.id)).Nodup && w.all fun c => c.init.all (·.2.all (w.opAsDeclared c.id)) &&
    c.decls.vars.all fun v => c.init.any (·.1 == some v.1)

end Clarity
