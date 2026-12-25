import Std.Data.HashMap
import Clarity.Effects

/-!
# Every way a function can end

`explore w p f` runs a function on unknown inputs, following `Clarity.Eval` step by step, and splits on every condition that it can't
decide. Each `Outcome` has the conditions under which it is reached, the result, and what is written and moved, in terms of the inputs
and of storage before the call.

Nothing here is proven. `Outcome` can be evaluated on given inputs, though, and `scripts/explore.sh` compares that with calls recorded on
the VM. What isn't followed is named in `Explored.gaps`:

* a call to a contract that isn't here, or that the caller names. It may return and change anything, also in the contract that calls it:
  the VM only refuses to run a function that is still running;
* a loop over a list that is unknown, or longer than `longest`.

Some things are taken for granted and not listed: arguments and stored values have their declared types, balances add up to no more than
the supply (`Balanced`), no owner moves more of a token than the VM can add up, and a public function is called by someone else than its
own contract, for someone else.
-/
namespace Clarity.Explore
open Clarity

/-! ## Terms -/

inductive Head where
  | lit (v : Value)
  /-- An argument, `tx-sender` or `contract-caller`. -/
  | input (name : String)
  /-- What storage held before the call, or after the unfollowed step `later`, if that isn't zero. -/
  | read (p : Principal) (o : Op) (later : Nat)
  /-- A built-in that uses no storage. Numbers are unbounded here: a path that aborts for that reason is another path. -/
  | op (o : Op)
  | tuple (names : List String)
  /-- What is in a `some` or an `ok`, and in an `err`. -/
  | inner | innerErr
  | ite | and | or
  /-- Does this built-in abort, given these arguments? -/
  | fails (o : PureOp)
  /-- What the unfollowed call `n` returned. Without a contract, that is the first argument. -/
  | result (n : Nat) (p : Option Principal) (f : String)
  /-- Something that isn't followed. -/
  | unknown (n : Nat) (what : String)
deriving DecidableEq, Repr

inductive T where
  | mk (hash : UInt64) (size : Nat) (type : Option Shape) (head : Head) (args : List T)

def T.hash : T → UInt64 | .mk h .. => h
def T.size : T → Nat | .mk _ n .. => n
def T.type : T → Option Shape | .mk _ _ t .. => t
def T.head : T → Head | .mk _ _ _ h _ => h
def T.args : T → List T | .mk _ _ _ _ as => as

/-- Terms share their parts, so most equal ones are the same object. -/
unsafe def T.eqImpl (a b : T) : Bool :=
  ptrAddrUnsafe a == ptrAddrUnsafe b ||
  a.hash == b.hash && a.size == b.size && decide (a.head = b.head) && a.args.length == b.args.length && (a.args.zip b.args).all fun (x, y) => x.eqImpl y
@[implemented_by T.eqImpl]
partial def T.eq (a b : T) : Bool :=
  a.hash == b.hash && a.size == b.size && decide (a.head = b.head) && a.args.length == b.args.length && (a.args.zip b.args).all fun (x, y) => x.eq y
instance : BEq T := ⟨T.eq⟩

def app (h : Head) (args : List T) (type : Option Shape := none) : T :=
  .mk (args.foldl (fun n a => mixHash n a.hash) (hash (reprStr h))) (args.foldl (fun n a => n + a.size) 1) type h args
instance : Inhabited T := ⟨app .and []⟩

def typeOf : Value → Option Shape
  | .uint _ => some .uint | .int _ => some .int | .bool _ => some .bool | .principal _ => some .principal
  | .buff b => some (.buff b.length)
  | .list (v :: vs) => (typeOf v).map (.list (vs.length + 1))
  | _ => none
def lit (v : Value) : T := app (.lit v) [] (typeOf v)
def yes : T := lit (.bool true)
def no : T := lit (.bool false)
def num (n : Nat) : T := lit (.uint n)

def T.val (t : T) : Option Value := match t.head with | .lit v => some v | _ => none

/-- An option or a response, if it is known which. -/
inductive View where
  | some (t : T) | none | ok (t : T) | err (t : T) | unknown
def T.view (t : T) : View := match t.head, t.args with
  | .op .mkSome, [a] => .some a
  | .op .mkOk, [a] => .ok a
  | .op .mkErr, [a] => .err a
  | .lit .none, _ => .none
  | .lit (.some v), _ => .some (lit v)
  | .lit (.ok v), _ => .ok (lit v)
  | .lit (.err v), _ => .err (lit v)
  | _, _ => .unknown

def T.fields? (t : T) : Option (List (String × T)) := match t.head with
  | .tuple ns => some (ns.zip t.args)
  | .lit (.tuple fs) => some (fs.map fun (n, v) => (n, lit v))
  | _ => none
def T.items? (t : T) : Option (List T) := match t.head with
  | .op .mkList => some t.args
  | .lit v => v.items.map (·.map lit)
  | _ => none

/-- Is it a response, or an option? -/
partial def T.isResponse (t : T) : Option Bool := match t.view, t.type, t.head, t.args with
  | .ok _, _, _, _ | .err _, _, _, _ => some true
  | .some _, _, _, _ | .none, _, _, _ => some false
  | _, some (.resp ..), _, _ => some true
  | _, some (.opt _), _, _ => some false
  | _, _, .ite, [_, a, b] => a.isResponse <|> b.isResponse
  | _, _, _, _ => none

def innerType : Option Shape → Option Shape
  | some (.opt t) | some (.resp t _) => some t
  | _ => none
def fieldType (f : String) : Option Shape → Option Shape
  | some (.field n t rest) => if n = f then some t else fieldType f (some rest)
  | _ => none
def itemType : Option Shape → Option Shape
  | some (.list _ t) => some t
  | some (.buff _) => some (.buff 1) | some (.ascii _) => some (.ascii 1) | some (.utf8 _) => some (.utf8 1)
  | _ => none

/-- The fields of a merged tuple. Those of `b` come first, so they are the ones found. -/
def mergeType (a : Shape) : Shape → Shape
  | .field n t rest => .field n t (mergeType a rest)
  | _ => a

def opType (o : Op) (as : List T) : Option Shape :=
  let first := (as.head?.bind (·.type))
  -- an option, even if it isn't known of what
  let opt (t : Option Shape) : Option Shape := some (.opt (t.getD .nil))
  match o with
  | .add | .sub | .mul | .div | .mod | .pow | .print => as.findSome? (·.type)
  | .lt | .le | .gt | .ge | .not | .isEq | .isSome | .isNone | .isOk | .isErr => some .bool
  | .mkSome => opt first
  | .mkList => first.map (.list as.length)
  | .merge => do
    let b ← as[1]?.bind (·.type)
    if b matches .field .. then return mergeType (← first) b else none
  | .defaultTo => first <|> (as[1]?.bind (innerType ·.type))
  | .get f => match first with
    | some (.opt t) => (fieldType f (some t)).map .opt
    | t => fieldType f t
  | .len | .buffToUint | .blockTime | .stacksHeight | .burnHeight | .tenureHeight | .stxSupply | .stxBalance | .ftBalance _ | .ftSupply _ => some .uint
  | .nftOwner .. | .sponsor => some (.opt .principal)
  | .blockInfo i _ => some <| .opt <| match i with
    | .miner => .principal
    | .headerHash | .idHeaderHash | .vrfSeed | .burnHash => .buff 32
    | _ => .uint
  | .burnHeader => some (.opt (.buff 32))
  | .contractHash => some (.resp (.buff 32) .uint)
  | .stxAccount => some (.field "locked" .uint (.field "unlock-height" .uint (.field "unlocked" .uint .nil)))
  | .pure p => match p with
    | .toInt | .buffToIntBe | .buffToIntLe => some .int
    | .toUint | .buffToUintLe => some .uint
    | .bitAnd | .bitOr | .bitXor | .bitNot | .shiftLeft | .shiftRight | .sqrti | .log2 | .append | .concat | .sized _ | .tokenName | .aContract => first
    | .stringToInt => some (.opt .int) | .stringToUint => some (.opt .uint)
    | .indexOf => some (.opt .uint)
    | .elementAt => opt (itemType first)
    | .asMaxLen | .slice | .replaceAt => opt first
    | .toConsensus => some (.opt (.buff maxBuff))
    | .fromConsensus t => some (.opt t)
    | .k1Recover | .k1Decompress => some (.resp (.buff 33) .uint)
    | .principalOf _ => some (.resp .principal .uint)
    | .k1Verify | .edVerify | .r1Verify _ | .merkleProof | .isStandard _ | .signed _ => some .bool
    | .sha256 | .sha512t256 | .keccak256 => some (.buff 32)
    | .hash160 => some (.buff 20)
    | _ => none
  | _ => none

def isNumber (t : T) : Bool := t.type matches some .uint | some .int

/-- Built-ins that depend on the chain or on the caller, and can't be worked out from their arguments. -/
def fromChain : Op → Bool
  | .blockTime | .stacksHeight | .burnHeight | .tenureHeight | .blockInfo .. | .burnHeader | .burnPox | .contractHash | .stxSupply | .sponsor => true
  | _ => false

/-! ### Building terms, simplified -/

def notT (t : T) : T := match t.val, t.head, t.args with
  | some (.bool b), _, _ => lit (.bool !b)
  | _, .op .not, [a] => a
  | _, _, _ => app (.op .not) [t] (some .bool)

def junction (h : Head) (unit : Bool) (ts : List T) : T :=
  let ts := (ts.flatMap fun t => if t.head = h then t.args else [t]).filter (·.val != some (.bool unit))
  if ts.any (·.val == some (.bool !unit)) then lit (.bool !unit) else
  let ts := ts.foldl (fun l t => if l.contains t then l else l ++ [t]) []
  if ts.any fun t => ts.contains (notT t) then lit (.bool !unit) else
  match ts with
  | [] => lit (.bool unit)
  | [t] => t
  | ts => app h ts (some .bool)
def andT : List T → T := junction .and true
def orT : List T → T := junction .or false

def iteT (c a b : T) : T :=
  if a == b then a else
  match c.val, a.val, b.val, c.head, c.args with
  | some (.bool true), _, _, _, _ => a
  | some (.bool false), _, _, _, _ => b
  | _, some (.bool true), _, _, _ => orT [c, b]
  | _, some (.bool false), _, _, _ => andT [notT c, b]
  | _, _, some (.bool true), _, _ => orT [notT c, a]
  | _, _, some (.bool false), _, _ => andT [c, a]
  | _, _, _, .op .not, [c] => app .ite [c, b, a] (a.type <|> b.type)
  | _, _, _, _, _ => app .ite [c, a, b] (a.type <|> b.type)

partial def eqT (a b : T) : T :=
  if a == b then yes else
  match a.val, b.val with
  | some x, some y => lit (.bool (decide (x = y)))
  | some (.bool x), none => if x then b else notT b
  | none, some (.bool y) => if y then a else notT a
  | _, _ =>
  match a.fields?, b.fields? with
  | some fs, some gs => if fs.map (·.1) = gs.map (·.1) then andT (fs.zipWith (fun f g => eqT f.2 g.2) gs) else plain
  | _, _ =>
  match a.view, b.view with
  | .some x, .some y | .ok x, .ok y | .err x, .err y => eqT x y
  | .some _, .none | .none, .some _ | .ok _, .err _ | .err _, .ok _ => no
  | .unknown, .none => notT (app (.op .isSome) [a] (some .bool))
  | .none, .unknown => notT (app (.op .isSome) [b] (some .bool))
  | _, _ => plain
where
  -- a constant comes second, and otherwise the order says nothing
  plain := if a.val.isSome || (b.val.isNone && b.hash < a.hash) then app (.op .isEq) [b, a] (some .bool) else app (.op .isEq) [a, b] (some .bool)

partial def isSomeT (t : T) : T := match t.view, t.head, t.args with
  | .some _, _, _ => yes
  | .none, _, _ => no
  | _, .ite, [c, a, b] => iteT c (isSomeT a) (isSomeT b)
  -- the field of an optional tuple; a tuple's own field can be optional, too
  | _, .op (.get _), [a] => if a.isResponse = some false then isSomeT a else plain
  | _, _, _ => plain
where plain := app (.op .isSome) [t] (some .bool)
partial def isOkT (t : T) : T := match t.view, t.head, t.args with
  | .ok _, _, _ => yes
  | .err _, _, _ => no
  | _, .ite, [c, a, b] => iteT c (isOkT a) (isOkT b)
  | _, _, _ => app (.op .isOk) [t] (some .bool)

/-- What is inside. For an `if` with one side that has nothing, that can only be the other side. -/
partial def innerT (t : T) : T := match t.view, t.head, t.args with
  | .some a, _, _ | .ok a, _, _ => a
  | _, .ite, [c, a, b] => match a.view, b.view with
    | .none, _ | .err _, _ => innerT b
    | _, .none | _, .err _ => innerT a
    | _, _ => iteT c (innerT a) (innerT b)
  | _, _, _ => app .inner [t] (innerType t.type)
partial def innerErrT (t : T) : T := match t.view, t.head, t.args with
  | .err a, _, _ => a
  | _, .ite, [c, a, b] => match a.view, b.view with
    | .ok _, _ => innerErrT b
    | _, .ok _ => innerErrT a
    | _, _ => iteT c (innerErrT a) (innerErrT b)
  | _, _, _ => app .innerErr [t] (match t.type with | some (.resp _ e) => some e | _ => none)

def tupleT (fs : List (String × T)) : T :=
  let put (l : List (String × T)) (f : String × T) := l.filter (·.1 < f.1) ++ [f] ++ l.filter (f.1 < ·.1)
  let fs := fs.foldl put []
  match fs.mapM fun f => f.2.val.map (f.1, ·) with
  | some vs => lit (.tuple vs)
  | none => app (.tuple (fs.map (·.1))) (fs.map (·.2)) (fs.foldr (fun f r => do return .field f.1 (← f.2.type) (← r)) (some .nil))

partial def getT (f : String) (t : T) : T := match t.fields?, t.head, t.args with
  | some fs, _, _ => (fs.lookup f).getD t
  | _, .op .merge, [a, b] => match b.fields? with
    | some fs => (fs.lookup f).getD (getT f a)
    | none => plain
  | _, .ite, [c, a, b] => if t.isResponse.isNone then iteT c (getT f a) (getT f b) else plain
  | _, _, _ => match t.view with
    | .some a => let r := getT f a; match r.val with | some v => lit (.some v) | none => app (.op .mkSome) [r] (r.type.map .opt)
    | .none => t
    | _ => plain
where plain := app (.op (.get f)) [t] (opType (.get f) [t])

/-- Numbers without bounds; the rest as `evalOp` has it, for built-ins that use no state. -/
def compute (o : Op) (vs : List Value) : Option Value :=
  let nat (f : Nat → Nat → Nat) : List Value → Option Value
    | .uint a :: r => (r.foldlM (init := a) fun x (v : Value) => match v with | .uint b => some (f x b) | _ => none).map Value.uint
    | _ => none
  let int (f : Int → Int → Int) : List Value → Option Value
    | .int a :: r => (r.foldlM (init := a) fun x (v : Value) => match v with | .int b => some (f x b) | _ => none).map Value.int
    | _ => none
  match o, vs with
  | .add, _ => nat (· + ·) vs <|> int (· + ·) vs
  | .mul, _ => nat (· * ·) vs <|> int (· * ·) vs
  | .sub, .int _ :: _ => int (· - ·) vs
  | .pow, [.uint a, .uint b] => some (.uint (if a ≤ 1 then a ^ min b 1 else a ^ min b 128))
  | .pow, [.int a, .int b] => if b < 0 then some (.int a) else some (.int (if a.natAbs ≤ 1 then a ^ (b.toNat % 2 + if b = 0 then 0 else 2) else a ^ min b.toNat 128))
  | _, _ => match evalOp ⟨.standard 0, .standard 0, .standard 0⟩ o vs { var _ _ := none, map _ _ _ := none, ft _ _ _ := 0, supply _ _ := 0, moved := [], events := [], time := 0, height := 0, burnHeight := 0 } with
    | .ok v _ => some v
    | _ => none

def opT (o : Op) (as : List T) : T :=
  let plain (o : Op) (as : List T) : T := app (.op o) as (opType o as)
  let folded := if fromChain o then none else (as.mapM fun t : T => t.val).bind (compute o)
  if let some v := folded then lit v else
  match o, as with
  | .not, [a] => notT a
  | .gt, [a, b] => plain .lt [b, a]
  | .ge, [a, b] => plain .le [b, a]
  | .lt, [a, b] => if a == b then no else plain .lt as
  | .le, [a, b] => if a == b then yes else plain .le as
  | .isEq, a :: r => andT (r.map (eqT a))
  | .isSome, [a] => isSomeT a
  | .isNone, [a] => notT (isSomeT a)
  | .isOk, [a] => isOkT a
  | .isErr, [a] => notT (isOkT a)
  | .get f, [a] => getT f a
  | .print, [a] => a
  | .defaultTo, [d, a] => (match a.view with
    | .some x => x
    | .none => d
    | _ => plain o as)
  | .merge, [a, b] => (match a.fields?, b.fields? with
    | some fs, some gs => tupleT (fs.filter (fun f => (gs.lookup f.1).isNone) ++ gs)
    | _, _ => plain o as)
  | .len, [a] => (match a.items? with
    | some l => num l.length
    | none => plain o as)
  | .add, a :: r =>
    -- one sum, with its constants together
    let all := (a :: r).flatMap fun t => if t.head = .op .add then t.args else [t]
    let (cs, ts) := all.partition fun t : T => t.val.isSome
    (match compute .add (cs.filterMap fun t : T => t.val) with
    | some c => let ts := if c == .uint 0 || c == .int 0 then ts else ts ++ [lit c]
                (match ts with | [t] => t | _ => plain .add ts)
    | none => plain .add ts)
  | .sub, [a, b] => if b.val == some (.uint 0) || b.val == some (.int 0) then a else if a == b then (if a.type = some .int then lit (.int 0) else num 0) else plain o as
  | .mul, [a, b] =>
    if a.val == some (.uint 0) || b.val == some (.uint 0) then num 0 else
    if a.val == some (.uint 1) then b else if b.val == some (.uint 1) then a else plain o as
  | .div, [a, b] => if b.val == some (.uint 1) then a else plain o as
  | _, _ => plain o as

/-! ## Linear arithmetic

Enough to see that `balance - amount` can't underflow once `amount <= balance` was checked. It only ever refutes. -/

/-- A sum that is at least zero. -/
structure Lin where
  terms : List (T × Int) := []
  const : Int := 0
deriving Inhabited

def Lin.add (a b : Lin) (k : Int := 1) : Lin :=
  let ts := b.terms.foldl (init := a.terms) fun l (t, c) =>
    if l.any (·.1 == t) then l.filterMap fun (u, d) => if u == t then (if d + k * c = 0 then none else some (u, d + k * c)) else some (u, d) else l ++ [(t, k * c)]
  { terms := ts, const := a.const + k * b.const }

partial def linear (t : T) : Lin := match t.val, t.head, t.args with
  | some (.uint n), _, _ => { const := n }
  | some (.int n), _, _ => { const := n }
  | _, .op .add, as => as.foldl (fun l a => l.add (linear a)) {}
  | _, .op .sub, [a, b] => (linear a).add (linear b) (-1)
  | _, .op .mul, [a, b] => match a.val, b.val with
    | some (.uint n), _ | some (.int n), _ => Lin.add {} (linear b) n
    | _, some (.uint n) | _, some (.int n) => Lin.add {} (linear a) n
    | _, _ => { terms := [(t, 1)] }
  | _, _, _ => { terms := [(t, 1)] }

/-- What holds of a number by itself. A product or a power may be the very one whose size is in question. -/
def bounds (t : T) : List Lin :=
  let own := if t.head = .op .mul || t.head = .op .pow then (if t.type = some .uint then [{ terms := [(t, 1)] }] else []) else
    if t.type = some .uint then [{ terms := [(t, 1)] }, { terms := [(t, -1)], const := maxUint }] else
    if t.type = some .int then [{ terms := [(t, 1)], const := -minInt }, { terms := [(t, -1)], const := maxInt }] else []
  own ++ match t.type, t.head, t.args with
  | some .uint, .op .div, [a, b] => match b.val with
    | some (.uint n) => if n = 0 then [] else
      let q : Lin := { terms := [(t, 1)] }
      [(linear a).add q (-n), (Lin.add { const := (n : Int) - 1 } q n).add (linear a) (-1)]
    | _ => [(linear a).add { terms := [(t, 1)] } (-1)]
  | some .uint, .op .mod, [a, b] => [(linear a).add { terms := [(t, 1)] } (-1), ((linear b).add { terms := [(t, 1)] } (-1)).add { const := 1 } (-1)]
  | _, _, _ => []

/-- Can't all of these hold? Eliminates one unknown after the other, and gives up when that gets long. -/
partial def refuted (ls : List Lin) (fuel : Nat := 12) : Bool :=
  if ls.any fun l => l.terms.isEmpty && l.const < 0 then true else
  let ls := ls.filter (!·.terms.isEmpty)
  if fuel = 0 || 80 < ls.length then false else
  let atoms := ls.foldl (init := ([] : List T)) fun l x => x.terms.foldl (init := l) fun l (t, _) => if l.contains t then l else t :: l
  let sides (t : T) := (ls.filter fun l => l.terms.any fun (u, c) => u == t && 0 < c, ls.filter fun l => l.terms.any fun (u, c) => u == t && c < 0)
  let cost (t : T) := let (a, b) := sides t; a.length * b.length
  match atoms with
  | [] => false
  | a :: rest =>
    let (t, _) := rest.foldl (init := (a, cost a)) fun (t, n) u => let m := cost u; if m < n then (u, m) else (t, n)
    let (ps, ns) := sides t
    let coeff (l : Lin) : Int := ((l.terms.find? (·.1 == t)).map (·.2)).getD 0
    let others := ls.filter fun l => coeff l = 0
    refuted (others ++ ps.flatMap fun p => ns.map fun n => Lin.add (Lin.add {} p (-(coeff n))) n (coeff p)) (fuel - 1)

/-! ## Paths -/

structure Fact where
  t : T
  holds : Bool
  /-- It only says that nothing aborted. -/
  quiet : Bool := false
deriving BEq

inductive Asset where
  | stx | ft (c : Principal) (token : String) | nft (c : Principal) (token : String)
deriving DecidableEq

/-- What a path has done, in order, for people to read. -/
inductive Act where
  | move (a : Asset) (what src dst : T)
  | mint (a : Asset) (what dst : T)
  | burn (a : Asset) (what src : T)
  | call (p : Option Principal) (f : String) (args : List T)
deriving BEq

inductive Entry where
  /-- A map's value and a token's owner are options here. -/
  | set (c : Cell) (key : Option T) (v : T)
  /-- After the unfollowed step `n`, anything may be different. -/
  | unseen (n : Nat)
  /-- After it, these may be. -/
  | blur (n : Nat) (cells : List Cell)
deriving BEq

/-- What a failed call undoes. -/
structure Store where
  /-- The newest first, as in the next two. -/
  log : List Entry := []
  acts : List Act := []
  /-- What left whom since the innermost open `as-contract?`. -/
  moved : List (Asset × T × T) := []
  /-- More may have moved. -/
  unsure : Bool := false

structure Path where
  facts : List Fact := []
  store : Store := {}
  /-- A step on it wasn't followed, so it may also abort. -/
  left : Bool := false
  /-- What set off the abort at its end. -/
  trigger : Option Fact := none

inductive End where
  | val (t : T) | ret (t : T) | abort (e : Err)
deriving BEq

abbrev Ends := List (Path × End)

/-- What a compared number says, if `t` is such a comparison and has this truth value. -/
def constraint (t : T) (v : Bool) : List Lin := match t.head, t.args with
  | .op .lt, [a, b] => if !isNumber a then [] else if v then [((linear b).add (linear a) (-1)).add { const := 1 } (-1)] else [(linear a).add (linear b) (-1)]
  | .op .le, [a, b] => if !isNumber a then [] else if v then [(linear b).add (linear a) (-1)] else [((linear a).add (linear b) (-1)).add { const := 1 } (-1)]
  | .op .isEq, [a, b] => if !(isNumber a && isNumber b) || !v then [] else let d := (linear a).add (linear b) (-1); [d, Lin.add {} d (-1)]
  | _, _ => []

/-- Can the facts not hold together with this one? -/
def Path.excludes (p : Path) (t : T) (v : Bool) : Bool :=
  let goal := constraint t v
  if goal.isEmpty then false else Id.run do
    let mut left := p.facts.flatMap fun f => constraint f.t f.holds
    let mut used := goal
    let mut atoms : List T := []
    -- only what has to do with it
    for _ in [0:4] do
      let new := (used.flatMap (·.terms.map (·.1))).foldl (init := ([] : List T)) fun l t => if atoms.contains t || l.contains t then l else t :: l
      if new.isEmpty then break
      atoms := atoms ++ new
      used := used ++ new.flatMap bounds
      let (near, far) := left.partition (·.terms.any fun (t, _) => atoms.contains t)
      used := used ++ near
      left := far
    return refuted used

partial def Path.decide (p : Path) (t : T) : Option Bool :=
  match t.val, t.head, t.args with
  | some (.bool b), _, _ => some b
  | _, .op .not, [a] => (p.decide a).map (!·)
  | _, .and, ts => let l := ts.map p.decide; if l.contains (some false) then some false else if l.all (· == some true) then some true else known
  | _, .or, ts => let l := ts.map p.decide; if l.contains (some true) then some true else if l.all (· == some false) then some false else known
  | _, _, _ => known
where
  covers (members : List T) (unit : Bool) : Bool := members.all fun m => t.args.contains m || p.facts.any fun f => f.t == m && f.holds = unit
  known : Option Bool :=
    match p.facts.find? (·.t == t) with
    | some f => some f.holds
    | none =>
      let other : Option Bool := match t.head, t.args with
        | .op .isEq, [a, b] => if b.val.isNone then none else
          -- it is another constant
          p.facts.findSome? fun f => match f.t.head, f.t.args with
            | .op .isEq, [c, d] => if f.holds && c == a && d.val.isSome && d.val != b.val then some false else none
            | _, _ => none
        | _, _ => none
      -- one that is known with more members, which are the reason no longer
      let wider := p.facts.any fun f => match t.head, f.t.head, f.holds with
        | .and, .and, false => covers f.t.args true
        | .or, .or, true => covers f.t.args false
        | _, _, _ => false
      if wider then some (t.head = .or) else
      other <|> if p.excludes t true then some false else if p.excludes t false then some true else none

/-- The path on which `t` is `v`, unless there is none. -/
partial def Path.assume (p : Path) (t : T) (v : Bool) (quiet : Bool := false) : Option Path :=
  match p.decide t with
  | some b => if b = v then some p else none
  | none => match t.head, t.args with
    | .op .not, [a] => p.assume a (!v) quiet
    | .and, ts => if v then ts.foldlM (fun p t => p.assume t true quiet) p else rest ts true
    | .or, ts => if v then rest ts false else ts.foldlM (fun p t => p.assume t false quiet) p
    | _, _ => add t
where
  add (t : T) : Option Path := some { p with facts := { t, holds := v, quiet } :: p.facts }
  /-- Leave out what is known to be no reason. -/
  rest (ts : List T) (unit : Bool) : Option Path :=
    let ts := ts.filter fun t => p.decide t != some unit
    match ts with
    | [t] => p.assume t v quiet
    | ts => add (if unit then andT ts else orT ts)

/-- Drop an `if` that the path has decided. -/
partial def Path.settle (p : Path) (t : T) : T := match t.head, t.args with
  | .ite, [c, a, b] => match p.decide c with
    | some true => p.settle a
    | some false => p.settle b
    | none => t
  | _, _ => t

/-! ## Running -/

inductive Called where
  | let_ (n : String) | fn (f : String) (args : List T)

structure Progress where
  fuel : Nat
  next : Nat := 1
  /-- What the source calls some of the terms. -/
  names : List (T × Called) := []
  gaps : List String := []
  /-- It stopped before it had seen every path. -/
  cut : Bool := false

abbrev M := StateM Progress

structure Here where
  w : World
  self : Principal
  sender : T
  caller : T
  /-- How many calls to other contracts are waiting. -/
  depth : Nat := 0
  env : List (String × T) := []
  /-- Leave a call to another contract as it is if it has more ways to end than this. -/
  short : Option Nat := none

def fresh : M Nat := modifyGet fun g => (g.next, { g with next := g.next + 1 })
def gap (s : String) : M Unit := modify fun g => if g.gaps.contains s then g else { g with gaps := g.gaps ++ [s] }

def andThen (rs : Ends) (k : Path → T → M Ends) : M Ends := do
  let mut out : List Ends := []
  for (p, e) in rs do
    match e with
    | .val t => out := (← k p t) :: out
    | e => out := [(p, e)] :: out
  return out.reverse.flatten

def thenRun (m : M Ends) (k : Path → T → M Ends) : M Ends := do andThen (← m) k

/-- Is there something to unwrap? -/
def full (t : T) : T := if t.isResponse = some false then isSomeT t else isOkT t

def value (p : Path) (t : T) : M Ends := return [(p, .val t)]
def leave (p : Path) (t : T) : M Ends := return [(p, .ret t)]
/-- If `c` was no question, the last condition before it led here. -/
def stop (p : Path) (e : Err) (c : T := yes) : M Ends :=
  return [({ p with trigger := if c.val.isNone then some { t := c, holds := true } else p.facts.find? (!·.quiet) }, .abort e)]

/-- Go on with both, as far as they are possible. -/
def both (p : Path) (c : T) (a b : Path → M Ends) (quiet : Bool := false) : M Ends := do
  let x ← match p.assume c true with | some p => a p | none => pure []
  let y ← match p.assume c false quiet with | some p => b p | none => pure []
  return x ++ y
def abortIf (p : Path) (c : T) (e : Err) (k : Path → M Ends) : M Ends := both p c (stop · e c) k (quiet := true)

/-- The number of items up to which a loop is followed one by one. -/
def longest : Nat := 20

/-- Leave out a term that is longer than anyone would read. -/
def small (t : T) : M T := do
  if t.size ≤ 600 then return t
  gap "a value is too long to follow"
  return app (.unknown (← fresh) "long value") [] t.type

/-- Both sides of a condition ended with a value and changed nothing: go on with one path. A response stays apart, since what is undone
depends on it, and so does anything that ends the function. -/
def join (c : T) (p : Path) (la lb : Nat) (as bs : Ends) : Ends :=
  let vals (rs : Ends) := rs.filter (·.2 matches .val _)
  let others (rs : Ends) := rs.filter (!·.2 matches .val _)
  let still (q : Path) := q.store.log.length = p.store.log.length && q.store.acts.length = p.store.acts.length && q.store.moved.length = p.store.moved.length &&
    q.store.unsure = p.store.unsure
  match vals as, vals bs with
  | [(pa, .val x)], [(pb, .val y)] =>
    let long := (pa.facts.take (pa.facts.length - la) ++ pb.facts.take (pb.facts.length - lb)).foldl (fun n f => n + f.t.size) (c.size + x.size + y.size)
    if still pa && still pb && x.isResponse != some true && y.isResponse != some true && long ≤ 600 then
      let more (q : Path) (n : Nat) (quiet : Bool) := andT (((q.facts.take (q.facts.length - n)).reverse.filter (·.quiet == quiet)).map fun f => if f.holds then f.t else notT f.t)
      let q := [true, false].foldl (init := some p) fun q quiet => q.bind (·.assume (iteT c (more pa la quiet) (more pb lb quiet)) true quiet)
      match q with
      | some q => others as ++ others bs ++ [({ q with left := pa.left || pb.left }, .val (iteT c x y))]
      | none => as ++ bs
    else as ++ bs
  | _, _ => as ++ bs

/-- Run one side or the other. -/
def branch (p : Path) (c : T) (a b : Path → M Ends) : M Ends := do
  match p.assume c true, p.assume c false with
  | some pa, none => a pa
  | none, some pb => b pb
  | some pa, some pb => return join c p pa.facts.length pb.facts.length (← a pa) (← b pb)
  | none, none => return []

/-! ### Storage -/

def owner? : Cell → Option Principal
  | .var p _ | .map p _ => some p
  -- a token's own contract alone can move it, too
  | .ft p _ | .supply p _ | .nft p _ => some p
  | .stx => none

def readCell (p : Path) (c : Cell) (key : Option T) (o : Op) (type : Option Shape) : T :=
  let at_ (n : Nat) : T := app (.read ((owner? c).getD (.standard 0)) o n) key.toList type
  let rec go : List Entry → T
    | [] => at_ 0
    | .set d k v :: rest => if d ≠ c then go rest else match key, k with
      | some a, some b => let e := eqT a b
        match p.decide e with
        | some true => v
        | some false => go rest
        | none => iteT e v (go rest)
      | _, _ => v
    | .unseen n :: _ => at_ n
    | .blur n cells :: rest => if cells.contains c then at_ n else go rest
  p.settle (go p.store.log)

def Path.write (p : Path) (c : Cell) (key : Option T) (v : T) : Path := { p with store.log := .set c key v :: p.store.log }
def Path.act (p : Path) (a : Act) : Path := { p with store.acts := a :: p.store.acts }
def Path.moves (p : Path) (a : Asset) (what src : T) : Path := { p with store.moved := (a, what, src) :: p.store.moved }

def someT (t : T) : T := opT .mkSome [t]
def errT (n : Nat) : T := lit (.err (.uint n))
def okTrue : T := lit (.ok (.bool true))
def addT (a b : T) : T := opT .add [a, b]
def subT (a b : T) : T := opT .sub [a, b]
def ltT (a b : T) : T := opT .lt [a, b]
def zero (a : T) : T := eqT a (num 0)

def guess : M Unit := gap "a value of an unknown type, which is taken to be an unsigned number or a response"
def guessNumber (as : List T) : M Unit := unless as.any (fun a => a.type = some .uint || a.type = some .int) do guess
def guessKind (t : T) : M Unit := if t.isResponse.isNone then guess else pure ()

/-- One arithmetic step, as `step` and `stepInt`. -/
def arithStep (p : Path) (o : Op) (a b : T) : M Ends := do
  guessNumber [a, b]
  let int := a.type = some .int || b.type = some .int
  let r := opT o [a, b]
  let over (k : Path → M Ends) (p : Path) : M Ends := abortIf p (ltT (lit (.int maxInt)) r) .overflow k
  let under (k : Path → M Ends) (p : Path) : M Ends := abortIf p (ltT r (lit (.int minInt))) (if o == .sub then .underflow else .overflow) k
  match o, int with
  | .add, false | .mul, false => abortIf p (ltT (num maxUint) r) .overflow (value · r)
  | .sub, false => abortIf p (ltT a b) .underflow (value · r)
  | .div, false | .mod, false => abortIf p (zero b) .divByZero (value · r)
  | .pow, false => abortIf p (andT [ltT (num (2 ^ 32 - 1)) b, ltT (num 1) a]) .arithmetic fun p => abortIf p (ltT (num maxUint) r) .overflow (value · r)
  | .add, true | .mul, true => over (under (value · r)) p
  | .sub, true =>
    -- the VM calls both an underflow
    abortIf p (orT [ltT (lit (.int maxInt)) r, ltT r (lit (.int minInt))]) .underflow (value · r)
  | .div, true | .mod, true =>
    abortIf p (orT [eqT b (lit (.int 0)), andT [eqT a (lit (.int minInt)), eqT b (lit (.int (-1)))]]) .divByZero (value · r)
  | .pow, true =>
    let two := lit (.int (2 ^ 32 - 1))
    let any := notT (orT [eqT a (lit (.int 1)), eqT b (lit (.int 1)), andT [eqT a (lit (.int 0)), notT (eqT b (lit (.int 0)))]])
    abortIf p (andT [any, orT [ltT b (lit (.int 0)), ltT two b]]) .arithmetic (over (under (value · r)))
  | _, _ => return []

/-- A built-in on terms, as `evalOp`. -/
def stepOp (h : Here) (o : Op) (as : List T) (p : Path) : M Ends :=
  let me := h.self
  match o, as with
  | .txSender, _ => value p h.sender
  | .contractCaller, _ => value p h.caller
  | .currentContract, _ => value p (lit (.principal me))
  | .sub, [a] => arithStep p .sub (if a.type = some .int then lit (.int 0) else num 0) a
  | .add, a :: r =>
    if a.type = some .int || as.any (·.type = some .int) then r.foldlM (fun rs b => andThen rs fun p x => arithStep p .add x b) [(p, .val a)]
    -- a sum of unsigned numbers only grows
    else do guessNumber as; let t := opT .add as; abortIf p (ltT (num maxUint) t) .overflow (value · t)
  | .sub, a :: r | .mul, a :: r | .div, a :: r | .mod, a :: r | .pow, a :: r => r.foldlM (fun rs b => andThen rs fun p x => arithStep p o x b) [(p, .val a)]
  | .unwrapPanic, [a] => do
    let a := p.settle a
    guessKind a
    abortIf p (notT (full a)) .unwrapPanic fun p => value p (innerT (p.settle a))
  | .unwrapErrPanic, [a] => abortIf p (isOkT a) .unwrapPanic fun p => value p (innerErrT (p.settle a))
  | .defaultTo, [d, a] => (match p.decide (isSomeT a) with
    | some true => value p (innerT (p.settle a))
    | some false => value p d
    | none => value p (opT o as))
  | .varGet n, _ => value p (readCell p (.var me n) none o (h.w.varType me n))
  | .varSet n _, [v] => value (p.write (.var me n) none v) yes
  | .mapGet n t, [k] => value p (entry n t k)
  | .mapSet n .., [k, v] => value (p.write (.map me n) k (someT v)) yes
  | .mapInsert n t _, [k, v] => both p (isSomeT (entry n t k)) (value · no) fun p => value (p.write (.map me n) k (someT v)) yes
  | .mapDelete n t, [k] => value (p.write (.map me n) k (lit .none)) (isSomeT (entry n t k))
  | .ftBalance t, [a] => value p (balance p t a)
  | .ftSupply t, _ => value p (supply p t)
  | .ftTransfer t, [a, src, dst] =>
    both p (zero a) (value · (errT 3)) fun p => both p (eqT src dst) (value · (errT 2)) fun p => both p (ltT (balance p t src) a) (value · (errT 1)) fun p =>
      let q := (p.write (.ft me t) src (subT (balance p t src) a)).write (.ft me t) dst (addT (balance p t dst) a)
      value ((q.act (.move (.ft me t) a src dst)).moves (.ft me t) a src) okTrue
  | .ftMint t cap, [a, dst] =>
    both p (zero a) (value · (errT 1)) fun p =>
      let s := addT (supply p t) a
      let go (p : Path) := value (((p.write (.supply me t) none s).write (.ft me t) dst (addT (balance p t dst) a)).act (.mint (.ft me t) a dst)) okTrue
      abortIf p (ltT (num maxUint) s) .overflow fun p => (match cap with
        | some c => abortIf p (ltT (num c) s) .supply go
        | none => go p)
  | .ftBurn t, [a, src] =>
    both p (orT [zero a, ltT (balance p t src) a]) (value · (errT 1)) fun p =>
      let q := (p.write (.supply me t) none (subT (supply p t) a)).write (.ft me t) src (subT (balance p t src) a)
      value ((q.act (.burn (.ft me t) a src)).moves (.ft me t) a src) okTrue
  | .nftOwner t u, [i] => value p (nft t u i)
  | .nftMint t u, [i, dst] => both p (isSomeT (nft t u i)) (value · (errT 1)) fun p =>
      value ((p.write (.nft me t) i (someT dst)).act (.mint (.nft me t) i dst)) okTrue
  | .nftTransfer t u, [i, src, dst] => both p (eqT src dst) (value · (errT 2)) fun p => held p t u i src fun p =>
      value (((p.write (.nft me t) i (someT dst)).act (.move (.nft me t) i src dst)).moves (.nft me t) i src) okTrue
  | .nftBurn t u, [i, src] => held p t u i src fun p =>
      value (((p.write (.nft me t) i (lit .none)).act (.burn (.nft me t) i src)).moves (.nft me t) i src) okTrue
  | .stxBalance, [a] => value p (stx p a)
  | .stxAccount, [a] =>
    let old (f : String) := getT f (app (.read (.standard 0) .stxAccount 0) [a] (opType .stxAccount []))
    value p (tupleT [("locked", old "locked"), ("unlock-height", old "unlock-height"), ("unlocked", stx p a)])
  | .stxSupply, _ => if p.store.log.all fun | .set c .. => c != .stx | .blur _ cs => !cs.contains .stx | .unseen _ => false then value p (opT o []) else unknown "stx-liquid-supply" (some .uint)
  | .stxTransfer, a :: src :: dst :: _ =>
    both p (zero a) (value · (errT 3)) fun p => both p (eqT src dst) (value · (errT 2)) fun p => payStx p a src fun p =>
      let q := (p.write .stx src (subT (stx p src) a)).write .stx dst (addT (stx p dst) a)
      value ((q.act (.move .stx a src dst)).moves .stx a src) okTrue
  | .stxBurn, [a, src] =>
    both p (zero a) (value · (errT 3)) fun p => payStx p a src fun p =>
      value (((p.write .stx src (subT (stx p src) a)).act (.burn .stx a src)).moves .stx a src) okTrue
  | .pure q, _ => (match q, as with
    | .refused, _ => stop p .check
    | .toInt, [a] => abortIf p (ltT (num (2 ^ 127 - 1)) a) .overflow (value · (opT o as))
    | .toUint, [a] => abortIf p (ltT a (lit (.int 0))) .underflow (value · (opT o as))
    | .sqrti, [a] => do
      guessNumber as
      if a.type = some .int then abortIf p (ltT a (lit (.int 0))) .arithmetic (value · (opT o as)) else value p (opT o as)
    | .log2, [a] => do
      guessNumber as
      abortIf p (if a.type = some .int then ltT a (lit (.int 1)) else zero a) .arithmetic (value · (opT o as))
    | .sized n, [a] => abortIf p (ltT (opT .len [a]) (num n)) .check (value · a)
    | .aContract, [a] | .tokenName, [a] => abortIf p (fails q as) (if q = .tokenName then .badName else .check) (value · a)
    | .k1Recover, _ | .k1Decompress, _ | .edVerify, _ | .merkleProof, _ | .principalOf _, _ => abortIf p (fails q as) .check (value · (opT o as))
    | .replaceAt, a :: _ => if a.type matches some (.list ..) || a.head = .op .mkList then value p (opT o as) else abortIf p (fails q as) .check (value · (opT o as))
    | _, _ => value p (opT o as))
  | _, _ => value p (opT o as)
where
  entry (n : String) (t : Shape) (k : T) : T := readCell p (.map h.self n) k (.mapGet n t) ((h.w.mapType h.self n).map (.opt ·.2))
  balance (p : Path) (t : String) (a : T) : T := readCell p (.ft h.self t) a (.ftBalance t) (some .uint)
  supply (p : Path) (t : String) : T := readCell p (.supply h.self t) none (.ftSupply t) (some .uint)
  stx (p : Path) (a : T) : T := readCell p .stx a .stxBalance (some .uint)
  nft (t : String) (u : Shape) (i : T) : T := readCell p (.nft h.self t) i (.nftOwner t u) (some (.opt .principal))
  held (p : Path) (t : String) (u : Shape) (i src : T) (k : Path → M Ends) : M Ends :=
    both p (isSomeT (nft t u i)) (fun p => both p (eqT (innerT (p.settle (nft t u i))) src) k (value · (errT 1))) (value · (errT 3))
  payStx (p : Path) (a src : T) (k : Path → M Ends) : M Ends :=
    both p (eqT src h.sender) (fun p => both p (ltT (stx p src) a) (value · (errT 1)) k) (value · (errT 4))
  unknown (s : String) (t : Option Shape) : M Ends := do gap s; value p (app (.unknown (← fresh) s) [] t)
  fails (q : PureOp) (as : List T) : T := match (as.mapM fun a : T => a.val).map (evalPure q) with
    | some (.error _) => yes
    | some (.value _) => no
    | _ => app (.fails q) as (some .bool)

/-- The allowances that `as-contract?` and `restrict-assets?` check at the end, as `closeAsContract`. `before` is the store at its start. -/
def closeAllowed (owner : T) (ks : List Allow) (vs : List T) (before : Store) (e : End) (p : Path) : M Ends := do
  let done (p : Path) : M Ends := return [({ p with store.moved := p.store.moved ++ before.moved, store.unsure := p.store.unsure || before.unsure }, e)]
  if ks.contains .all then return ← done p
  let failed (t : T) (p : Path) : M Ends := return [({ p with store := before }, .val (opT .mkErr [t]))]
  -- each allowance with its arguments
  let mut rest := vs
  let mut all : List (Nat × Allow × List T) := []
  for (k, i) in ks.zipIdx do
    let n := match k with | .ft _ | .nft _ => 2 | .ftNamed | .nftNamed => 3 | .stx | .stacking => 1 | .pox | .all => 0
    all := all ++ [(i, k, rest.take n)]
    rest := rest.drop n
  let mut clear := !p.store.unsure
  let mut limits : List (Asset × String × Principal × Nat × T) := []
  for (i, k, vs) in all do
    let known : Option (Asset × String × Principal × T) := match k, vs with
      | .stx, [a] => some (.stx, "", .standard 0, a)
      | .ft t, [c, a] => (contract c).map fun c => (.ft c t, t, c, a)
      | .nft t, [c, a] => (contract c).map fun c => (.nft c t, t, c, a)
      | .ftNamed, [c, t, a] => do let c ← contract c; let t ← text t; return (.ft c t, t, c, a)
      | .nftNamed, [c, t, a] => do let c ← contract c; let t ← text t; return (.nft c t, t, c, a)
      | _, _ => none
    match known, k with
    | some (a, t, c, l), _ => limits := limits ++ [(a, t, c, i, l)]
    | none, .stacking | none, .pox => pure ()
    | none, _ => clear := false
  let assets := (p.store.moved.map (·.1)).eraseDups
  let covers (a : Asset) : Asset × String × Principal × Nat × T → Bool := fun (b, t, c, _) => a = b || t = "*" && match a, b with
    | .ft d _, .ft .. | .nft d _, .nft .. => c = d
    | _, _ => false
  -- by the number of the allowance, when it is exceeded
  let mut found : List (Nat × T) := []
  for a in assets do
    let mine := p.store.moved.filterMap fun (b, x, who) => if a = b then some (x, eqT who owner) else none
    let ls := limits.filter (covers a)
    match a with
    | .nft .. =>
      for i? in [ls.filter (·.1 = a), ls.filter (·.1 ≠ a)] do
        if let (_, _, _, i, _) :: _ := i? then
          for (x, own) in mine do found := found ++ [(i, andT [own, notT (orT (i?.map fun (_, _, _, _, ids) => isIn x ids))])]
      if ls.isEmpty then found := found ++ mine.map fun (_, own) => (128, own)
    | _ =>
      let total := mine.foldl (fun s (x, own) => addT s (iteT own x (num 0))) (num 0)
      if ls.isEmpty then found := found ++ [(128, ltT (num 0) total)]
      else found := found ++ ls.map fun (_, _, _, i, l) => (i, ltT l total)
  let numbers := (List.range ks.length ++ [128]).filter fun i => found.any (·.1 = i)
  let rec go : List Nat → Path → M Ends
    | [], p => done p
    | i :: is, p => both p (orT ((found.filter (·.1 = i)).map (·.2))) (failed (num i)) (go is)
  if clear then go numbers p else do
    gap "whether an allowance is exceeded"
    let n ← fresh
    both p (app (.unknown n "an allowance is exceeded") [] (some .bool)) (failed (app (.unknown n "the number of the allowance") [] (some .uint))) (go numbers)
where
  contract (t : T) : Option Principal := match t.val with | some (.principal p) => some p | _ => none
  text (t : T) : Option String := match t.val with | some (.ascii s) => some s | _ => none
  isIn (x l : T) : T := match l.items? with
    | some ts => orT (ts.map (eqT x))
    | none => isSomeT (opT (.pure .indexOf) [l, x])

/-- What `cells` a private function can change, for a loop that isn't followed. -/
def loopCells (w : World) (p : Principal) (f : String) : List Cell :=
  ((reached w 2000 [(p, f)] []).flatMap fun (p, f) => match w.find p f with
    | none => []
    | some fd => fd.body.writes p).eraseDups

def named (t : T) (c : Called) : M Unit := do
  if 5 ≤ t.size then modify fun g => match g.names.find? (·.1 == t) with
    | none => { g with names := g.names ++ [(t, c)] }
    | some (_, .fn ..) => if c matches .let_ _ then { g with names := g.names.map fun x => if x.1 == t then (t, c) else x } else g
    | _ => g

mutual
partial def run (h : Here) (e : Expr) (p : Path) : M Ends := do
  if (← get).fuel = 0 then modify ({ · with cut := true }); return []
  -- a step costs more the more is known, since every condition is held against it
  modify fun g => { g with fuel := g.fuel - (1 + p.facts.length + p.facts.foldl (fun n f => n + f.t.size) 0 / 20) }
  let with_ (n : String) (t : T) := run { h with env := (n, t) :: h.env }
  match e with
  | .lit v => value p (lit v)
  | .var n => value p (p.settle ((h.env.lookup n).getD (app (.unknown 0 n) [])))
  | .let1 n a b => andThen (← run h a p) fun p t => do
    let t ← small t
    unless n.endsWith "#" do named t (.let_ n)
    with_ n t b p
  | .seq a b => andThen (← run h a p) fun p _ => run h b p
  | .ite c a b => andThen (← run h c p) fun p c => branch p c (run h a) (run h b)
  | .ret a => return (← run h a p).map fun (p, e) => (p, match e with | .val t => .ret t | e => e)
  | .op o es => runArgs h es p fun p as => do
    andThen (← stepOp h o as p) fun p t => return [(p, .val (← small t))]
  | .tuple ns es => runArgs h es p fun p as => value p (tupleT (ns.zip as).reverse)
  | .tryE a =>
    andThen (← run h a p) fun p t => do
      let t := p.settle t
      guessKind t
      both p (full t) (fun p => value p (innerT (p.settle t)))
        (fun p => leave p (if t.isResponse = some false then lit .none else opT .mkErr [innerErrT (p.settle t)]))
  | .unwrapE a b =>
    andThen (← run h a p) fun p t => thenRun (run h b p) fun p u => do
      guessKind (p.settle t)
      both p (full (p.settle t)) (fun p => value p (innerT (p.settle t))) (fun p => leave p u)
  | .unwrapErrE a b =>
    andThen (← run h a p) fun p t => thenRun (run h b p) fun p u =>
      both p (isOkT t) (fun p => leave p u) (fun p => value p (innerErrT (p.settle t)))
  | .matchOpt a n b c =>
    andThen (← run h a p) fun p t =>
      branch p (isSomeT t) (fun p => with_ n (innerT (p.settle t)) b p) (run h c)
  | .matchRes a n b m c =>
    andThen (← run h a p) fun p t =>
      branch p (isOkT t) (fun p => with_ n (innerT (p.settle t)) b p) (fun p => with_ m (innerErrT (p.settle t)) c p)
  | .call f es => runArgs h es p fun p as => callFn h false h.self f as p
  | .callContract q f es => runArgs h es p fun p as => callFn h true q f as p
  | .callTrait x t f es => runArgs h es p fun p as => do
    let c := p.settle ((h.env.lookup x).getD (app (.unknown 0 x) []))
    (match c.val with
    | some (.principal q) => if q = h.self then stop p .check else callFn h true q f as p
    | _ =>
      let result := ((h.w.contract t.1).bind fun d => (lookup d.decls.traits t.2).bind (lookup · f)).map (·.2)
      unseen none f (c :: as) result p)
  | .asContract ks es b => runArgs h es p fun p vs => closed (lit (.principal h.self)) ks vs p (run (itself h) b)
  | .restrict o ks es b => andThen (← run h o p) fun p o => runArgs h es p fun p vs => closed o ks vs p (run h b)
  | .asSelf b => run (itself h) b p
  | .fold f a b =>
    andThen (← run h a p) fun p l => thenRun (run h b p) fun p i =>
      (match (p.settle l).items? with
      | some ts => if longest < ts.length then loop h "fold" f [l, i] i.type p else ts.foldlM (fun rs t => andThen rs fun p acc => callFn h false h.self f [t, acc] p) [(p, .val i)]
      | none => loop h "fold" f [l, i] i.type p)
  | .map f es =>
    runArgs h es p fun p ls =>
      (match ls.mapM fun l => (p.settle l).items? with
      | some (l :: more) => if longest < l.length then loop h "map" f ls none p else
        let ls := more
        let rows := (List.range (ls.foldl (fun n l => min n l.length) l.length)).map fun i => (l :: ls).filterMap (·[i]?)
        many rows (fun p row => callFn h false h.self f row p) p fun p ts => value p (listT ts)
      | _ => loop h "map" f ls none p)
  | .filter f a =>
    andThen (← run h a p) fun p l =>
      (match (p.settle l).items?, l.val with
      | some ts, none | some ts, some (.list _) =>
        if longest < ts.length then loop h "filter" f [l] l.type p else
        many ts (fun p t => thenRun (callFn h false h.self f [t] p) fun p k => both p k (value · yes) (value · no)) p fun p ks =>
          value p (listT ((ts.zip ks).filterMap fun (t, k) => if k == yes then some t else none))
      | _, _ => loop h "filter" f [l] l.type p)
where
  itself (h : Here) : Here := let me := lit (.principal h.self); { h with sender := me, caller := me }
  listT (ts : List T) : T := match ts.mapM (·.val) with
    | some vs => lit (.list vs)
    | none => app (.op .mkList) ts
  closed (owner : T) (ks : List Allow) (vs : List T) (p : Path) (body : Path → M Ends) : M Ends := do
    let rs ← body { p with store.moved := [], store.unsure := false }
    let out ← rs.mapM fun (q, e) => closeAllowed owner ks vs p.store (match e with | .val t => .val (opT .mkOk [t]) | e => e) q
    return out.flatten

/-- One after the other, with all results. -/
partial def many {α : Type} (l : List α) (f : Path → α → M Ends) (p : Path) (k : Path → List T → M Ends) (done : List T := []) : M Ends := do
  match l with
  | [] => k p done.reverse
  | a :: l => andThen (← f p a) fun p t => many l f p k (t :: done)

partial def runArgs (h : Here) (es : List Expr) (p : Path) (k : Path → List T → M Ends) : M Ends := many es (fun p e => run h e p) p k

/-- A loop over a list whose items aren't known. -/
partial def loop (h : Here) (what f : String) (as : List T) (type : Option Shape) (p : Path) : M Ends := do
  let n ← fresh
  gap s!"{what} {f}, over a list that is unknown or has more than {longest} items"
  let cells := loopCells h.w h.self f
  -- it may call a contract that isn't here
  let open_ := !changesOnly h.w h.self f cells
  let entry := if open_ then [Entry.unseen n] else []
  let store := { p.store with
    log := (if cells.isEmpty then [] else [.blur n cells]) ++ entry ++ p.store.log
    acts := if cells.isEmpty && !open_ then p.store.acts else .call (some h.self) f as :: p.store.acts
    unsure := p.store.unsure || open_ || cells.any fun | .ft .. | .nft .. | .stx => true | _ => false }
  value { p with store, left := true } (app (.unknown n s!"{what} {f}") as type)

/-- A call to a function that isn't here. -/
partial def unseen (q : Option Principal) (f : String) (as : List T) (type : Option Shape) (p : Path) : M Ends := do
  let n ← fresh
  gap <| match q with
    | some q => s!"a call to {f} of {q.text}, which isn't here"
    | none => s!"a call to {f} of a contract that the caller names"
  let store := { p.store with log := .unseen n :: p.store.log, acts := .call q f as :: p.store.acts, unsure := true }
  value { p with store, left := true } (app (.result n q f) as type)

/-- A call to a public function of another contract, as one step. If it returns an error, it has changed nothing. -/
partial def whole (h : Here) (q : Principal) (f : String) (as : List T) (p : Path) : M Ends := do
  let n ← fresh
  let cells := loopCells h.w q f
  let open_ := !changesOnly h.w q f cells
  gap s!"the call to {f} of {q.text}, which is long: explore it by itself"
  -- a response of types that aren't looked up
  let t := app (.result n q f) as (some (.resp .nil .nil))
  let entries := (if cells.isEmpty then [] else [Entry.blur n cells]) ++ if open_ then [Entry.unseen n] else []
  let store := { p.store with
    log := entries ++ p.store.log, acts := .call q f as :: p.store.acts
    unsure := p.store.unsure || open_ || cells.any fun | .ft .. | .nft .. | .stx => true | _ => false }
  both { p with left := true } (isOkT t) (fun p => value { p with store } t) (value · t)

partial def callFn (h : Here) (inter : Bool) (q : Principal) (f : String) (as : List T) (p : Path) : M Ends := do
  let some fd := h.w.find q f | unseen (some q) f as none p
  if 64 < h.depth then gap "calls that are nested too deep"; modify ({ · with cut := true }); return []
  if inter && fd.kind = .pub then if let some most := h.short then
    -- try it with little to spend, and forget about that if it's too much
    let g ← get
    let (rs, g') := (callFn { h with short := none } true q f as p).run { g with fuel := min g.fuel 4000 }
    if !g'.cut && rs.length ≤ most && g'.gaps.length = g.gaps.length then
      set { g' with fuel := g.fuel - (min g.fuel 4000 - g'.fuel) }
      return rs
    return ← whole h q f as p
  let inside : Here := { h with self := q, caller := if inter then lit (.principal h.self) else h.caller, env := fd.params.zip as
                                depth := if inter then h.depth + 1 else h.depth }
  let rs ← run inside fd.body p
  if fd.kind != .pub then
    match rs.filter (·.2 matches .val _ | .ret _) with
    | [(_, .val t)] | [(_, .ret t)] => unless f.contains '#' do named t (.fn f as)
    | _ => pure ()
  settleAll fd.kind p rs
where
  /-- As `closeCall`. -/
  settleAll (k : FnKind) (p : Path) (rs : Ends) : M Ends := do
    let out ← rs.mapM fun (q, e) => match e with
      | .abort e => return [(if k = .priv then q else { q with store := p.store }, End.abort e)]
      | .val t | .ret t => match k with
        | .priv => value q t
        | .readOnly => value { q with store := p.store } t
        | .pub =>
          let t := q.settle t
          both q (isOkT t) (value · t) fun q => value { q with store := p.store } (opT .mkErr [innerErrT (q.settle t)])
    return out.flatten
end

/-! ## The answer -/

/-- One way to end: any of the conditions in `when_`, with its facts all together, leads to it. -/
structure Outcome where
  when_ : List (List Fact)
  result : End
  store : Store
  /-- Something on the way wasn't followed. -/
  left : Bool
  /-- What sets it off, for an abort. `none` if that happens in any case. -/
  triggers : List (Option Fact)

structure Explored where
  params : List String := []
  outcomes : List Outcome
  names : List (T × Called)
  gaps : List String
  cut : Bool

/-- Every path is there, and nothing on it was left out. -/
def Explored.complete (e : Explored) : Bool := e.gaps.isEmpty && !e.cut

def sender : T := app (.input "tx-sender") [] (some .principal)
def caller : T := app (.input "contract-caller") [] (some .principal)

/-- Every way in which a call to `f` can end, as far as `fuel` goes. -/
def exploreWith (w : World) (p : Principal) (f : String) (fuel : Nat) (short : Option Nat) : Explored :=
  match w.find p f with
  | none => { outcomes := [], names := [], gaps := ["no such function"], cut := true }
  | some fd =>
    let me := lit (.principal p)
    let args := (fd.params.zip fd.types).map fun (n, t) => app (.input n) [] (some (match t with | .trait _ => .principal | t => t))
    let h : Here := { w, self := p, sender, caller, short }
    -- its own code can call the others while it acts as itself
    let start : Path := { facts := if fd.kind = .pub then [sender, caller].map fun t => { t := eqT t me, holds := false, quiet := true } else [] }
    let go : M Ends := do
      let rs ← run { h with env := fd.params.zip args } fd.body start
      callFn.settleAll fd.kind start rs
    let (rs, g) := go.run { fuel }
    -- those that end alike are one
    let outcomes := rs.foldl (init := ([] : List Outcome)) fun os (q, e) =>
      let facts := q.facts.reverse.drop start.facts.length
      let alike (o : Outcome) := o.result == e && o.store.log == q.store.log && o.store.acts == q.store.acts
      if os.any alike then os.map fun o => if alike o then { o with when_ := o.when_ ++ [facts], left := o.left || q.left, triggers := o.triggers ++ [q.trigger] } else o
      else os ++ [{ when_ := [facts], result := e, store := q.store, left := q.left, triggers := [q.trigger] }]
    { params := fd.params, outcomes, names := g.names, gaps := g.gaps, cut := g.cut }

/-- Follows every call, unless that gets too long to read. Then long calls to other contracts stay what they are. -/
def explore (w : World) (p : Principal) (f : String) (fuel : Nat := 60000) : Explored :=
  let all := exploreWith w p f fuel none
  if !all.cut && all.outcomes.length ≤ 25 then all else
  let less := exploreWith w p f fuel (some 8)
  if !all.cut && (less.cut || all.complete && all.outcomes.length ≤ 2 * less.outcomes.length) then all else less

/-! ## In order

The first outcome whose conditions hold is the one that happens, unless something aborts. So each needs only the conditions that don't
follow from the ones before it. -/

instance : Hashable T := ⟨T.hash⟩

/-- Is `goal` so if all of `known` is and none of the ways in `before` applies? Facts are numbers here, and `f ^^^ 1` is the opposite of `f`. -/
def follows (size : Nat) (before : List (List Nat)) (known : List Nat) (goal : Nat) : Bool := Id.run do
  let mut held := Array.replicate size false
  for f in known do held := held.set! f true
  let mut more := true
  while more && !held[goal]! do
    more := false
    for way in before do
      if way.any fun f => held[f ^^^ 1]! then continue
      if let [f] := way.filter (!held[·]!) then
        held := held.set! (f ^^^ 1) true
        more := true
  return held[goal]!

/-- The outcomes that don't abort, those with the fewest conditions first, each with the conditions that are left. -/
def Explored.inOrder (e : Explored) : List (Outcome × List (List Fact)) := Id.run do
  let least (o : Outcome) := o.when_.foldl (fun n w => min n (w.filter (!·.quiet)).length) 1000
  let os := (e.outcomes.filter (!·.result matches .abort _)).mergeSort fun a b => least a ≤ least b
  let mut numbers : Std.HashMap T Nat := {}
  for o in os do for way in o.when_ do for f in way do
    if !numbers.contains f.t then numbers := numbers.insert f.t (2 * numbers.size)
  let size := 2 * numbers.size
  let number (f : Fact) := numbers.getD f.t 0 + if f.holds then 1 else 0
  let mut before : List (List Nat) := []
  let mut done := #[]
  for o in os do
    let mut ways : List (List (Nat × Fact)) := []
    for way in o.when_ do
      let mut kept := ((way.filter (!·.quiet)).map fun f => (number f, f)).foldl (fun l f => if l.any (·.1 == f.1) then l else l ++ [f]) []
      -- an early condition is the first to go
      for f in kept do
        let rest := kept.filter (·.1 != f.1)
        if follows size before (rest.map (·.1)) f.1 then kept := rest
      ways := ways ++ [kept]
    let short := ways.map (·.map (·.1))
    let needed := (ways.zip short).zipIdx.filter fun ((_, a), i) =>
      !short.zipIdx.any fun (b, j) => (b.length < a.length || b.length = a.length && j < i) && b.all a.contains
    before := before ++ needed.map (·.1.2)
    done := done.push (o, needed.map (·.1.1.map (·.2)))
  return done.toList

/-! ## What it means for given inputs -/

structure Inputs where
  args : List (String × Value)
  sender : Principal
  caller : Principal
  state : State

/-- `none` if it depends on something that wasn't followed. -/
partial def T.value (i : Inputs) (t : T) : Option Value :=
  let ctx (p : Principal) : Ctx := ⟨i.sender, i.caller, p⟩
  let run (p : Principal) (o : Op) (vs : List Value) : Option Value := match evalOp (ctx p) o vs i.state with | .ok v _ => some v | _ => none
  match t.head, t.args with
  | .lit v, _ => some v
  | .input "tx-sender", _ => some (.principal i.sender)
  | .input "contract-caller", _ => some (.principal i.caller)
  | .input n, _ => i.args.lookup n
  | .read p o 0, as => do run p o (← as.mapM (·.value i))
  | .op o, as => do
    let vs ← as.mapM (·.value i)
    if fromChain o then run (.standard 0) o vs else compute o vs
  | .tuple ns, as => do return .tuple (mkFields ns (← as.mapM (·.value i)))
  | .inner, [a] => do match ← a.value i with | .some v | .ok v => some v | _ => none
  | .innerErr, [a] => do match ← a.value i with | .err v => some v | _ => none
  | .ite, [c, a, b] => do match ← c.value i with | .bool true => a.value i | .bool false => b.value i | _ => none
  | .and, as => junction as true
  | .or, as => junction as false
  | .fails o, as => do match evalPure o (← as.mapM (·.value i)) with | .error _ => some (.bool true) | .value _ => some (.bool false) | _ => none
  | _, _ => none
where
  /-- In order, and not beyond the first that settles it. -/
  junction (as : List T) (unit : Bool) : Option Value := as.foldl (init := some (.bool unit)) fun r a => match r with
    | some (.bool b) => if b = unit then a.value i else r
    | none => match a.value i with | some (.bool b) => if b = unit then none else some (.bool b) | _ => none
    | r => r

/-- Does one of these ways apply to these inputs? -/
def anyHolds (ways : List (List Fact)) (i : Inputs) : Option Bool :=
  let one (fs : List Fact) : Option Bool := fs.foldl (init := some true) fun r f => match r, (f.t.value i) with
    | some false, _ => some false
    | r, some (.bool b) => if b = f.holds then r else some false
    | _, _ => none
  let l := ways.map one
  if l.contains (some true) then some true else if l.all (· == some false) then some false else none

def Outcome.reached (o : Outcome) (i : Inputs) : Option Bool := anyHolds o.when_ i

partial def T.isOpen (t : T) : Bool := (t.head matches .unknown ..) || t.args.any T.isOpen

/-- Something that wasn't followed is on the way to it, or left a value in it that isn't known. -/
def Outcome.isOpen (o : Outcome) : Bool := o.left || o.when_.any (·.any (·.t.isOpen)) || (match o.result with | .val t | .ret t => t.isOpen | .abort _ => false) ||
  o.store.log.any fun | .set _ k v => k.any T.isOpen || v.isOpen | _ => true

/-- The state it leaves, apart from events and the record of what moved. -/
def Outcome.after (o : Outcome) (i : Inputs) : Option State :=
  o.store.log.reverse.foldlM (init := i.state) fun s e => do
    let .set c k v := e | none
    let v ← v.value i
    let k ← match k with | some k => (k.value i).map some | none => some none
    match c, k, v with
    | .var p n, _, v => some (s.setVar p n v)
    | .map p n, some k, .some v => some (s.setMap p n k (some v))
    | .map p n, some k, .none => some (s.setMap p n k none)
    | .ft p t, some (.principal a), .uint n => some (s.setFt p t a n)
    | .supply p t, _, .uint n => some (s.setSupply p t n)
    | .nft p t, some k, .some (.principal a) => some (s.setNft p t k (some a))
    | .nft p t, some k, .none => some (s.setNft p t k none)
    | .stx, some (.principal a), .uint n => some (s.setStx a n)
    | _, _, _ => none

end Clarity.Explore
