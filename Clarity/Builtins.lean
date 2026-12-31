import Clarity.Syntax
import Clarity.Consensus
import Clarity.Curves
import Clarity.Bitcoin

/-!
# Built-ins that use no state

Each gives a value or a runtime error, or has no answer when its arguments have the wrong type, which the official type
checker rules out.
-/
namespace Clarity

def maxUint : Nat := 2 ^ 128 - 1
def minInt : Int := -2 ^ 127
def maxInt : Int := 2 ^ 127 - 1

/-- What ends a whole transaction. -/
inductive Err where
  | overflow | underflow | divByZero | unwrapPanic
  /-- An argument that arithmetic has no answer for, such as the logarithm of zero. -/
  | arithmetic
  /-- Minting past a token's maximum supply. -/
  | supply
  /-- A check that the VM makes while it runs, and that the type checker let through. -/
  | check
  /-- An allowance for a token whose name can't be one. -/
  | badName
deriving Repr, DecidableEq

/-- Can this be the name of something in Clarity? -/
def isTokenName (t : String) : Bool :=
  ["-", "+", "=", "/", "*", "<", ">", "<=", ">="].contains t || match t.toList with
    | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || ['-', '_', '!', '?', '+', '<', '>', '=', '/', '*'].contains c
    | [] => false

inductive Answer where
  | value (v : Value)
  | error (e : Err)
  | illTyped
  /-- The VM has an answer here, and the model doesn't know which. -/
  | noAnswer (what : String)

/-! ## Numbers -/

/-- The 128-bit pattern of a signed number (two's complement), and back. -/
def bits (i : Int) : Nat := (i % 2 ^ 128).toNat
def ofBits (n : Nat) : Int := if n < 2 ^ 127 then n else (n : Int) - 2 ^ 128

/-- Combine numbers of one type bit by bit. -/
def bitwise (f : Nat → Nat → Nat) : Value → List Value → Answer
  | v, [] => .value v
  | .uint a, .uint b :: r => bitwise f (.uint (f a b)) r
  | .int a, .int b :: r => bitwise f (.int (ofBits (f (bits a) (bits b)))) r
  | _, _ => .illTyped

def digits : List Char → Option Nat
  | [] => none
  | cs => cs.foldlM (init := 0) fun n c => if '0' ≤ c ∧ c ≤ '9' then some (10 * n + (c.toNat - 48)) else none

/-- A sign is allowed, but nothing else beside digits. -/
def readInt (cs : List Char) : Value :=
  let i : Option Int := match cs with
    | '-' :: cs => (digits cs).map fun n => -(n : Int)
    | '+' :: cs => (digits cs).map fun n => (n : Int)
    | cs => (digits cs).map fun n => (n : Int)
  match i with
  | some i => if minInt ≤ i ∧ i ≤ maxInt then .some (.int i) else .none
  | none => .none
def readUint (cs : List Char) : Value :=
  match digits (match cs with | '+' :: cs => cs | cs => cs) with
  | some n => if n ≤ maxUint then .some (.uint n) else .none
  | none => .none

/-! ## Sequences -/

/-- The items of a sequence. Those of a buffer or string are buffers or strings of length one. -/
def Value.items : Value → Option (List Value)
  | .list vs => Option.some vs
  | .buff bs => Option.some (bs.map fun b => .buff [b])
  | .ascii s => Option.some (s.toList.map fun c => .ascii (String.singleton c))
  | .utf8 s => Option.some (s.toList.map fun c => .utf8 (String.singleton c))
  | _ => Option.none

/-- A sequence of the same type as `v`, of these items. -/
def Value.ofItems : (v : Value) → List Value → Value
  | .list _, vs => .list vs
  | .buff _, vs => .buff (vs.flatMap fun | .buff b => b | _ => [])
  | .ascii _, vs => .ascii (String.join (vs.map fun | .ascii s => s | _ => ""))
  | .utf8 _, vs => .utf8 (String.join (vs.map fun | .utf8 s => s | _ => ""))
  | v, _ => v

mutual
/-- Does every type that has `a` have `x` too? Buffers, strings and lists may be shorter. -/
def Value.within : (a x : Value) → Bool
  | .uint _, .uint _ | .int _, .int _ | .bool _, .bool _ | .principal _, .principal _ => true
  | .buff a, .buff b => decide (b.length ≤ a.length)
  | .ascii a, .ascii b | .utf8 a, .utf8 b => decide (b.length ≤ a.length)
  | .none, .none | .some _, .none => true
  | .some a, .some b | .ok a, .ok b | .err a, .err b => a.within b
  | .tuple a, .tuple b => withinFields a b
  | .list a, .list b => decide (b.length ≤ a.length) && withinItems a b
  | _, _ => false
def withinFields : (a x : List (String × Value)) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => decide (n = m) && a.within b && withinFields as bs
  | _, _ => false
def withinItems : (a x : List Value) → Bool
  | a :: as, b :: bs => a.within b && withinItems as bs
  | _, [] => true
  | _, _ :: _ => false
end

/-- Does every value of `x`'s type have the same size? -/
def Value.fixed : Value → Bool
  | .uint _ | .int _ | .bool _ | .principal _ => true
  | _ => false

/-- Can `x` be an item of the buffer or string `v`? The type checker lets an empty one through, but the VM doesn't. -/
def Value.holds : (v x : Value) → Bool
  | .buff _, .buff b => b.length = 1
  | .ascii _, .ascii s | .utf8 _, .utf8 s => s.length = 1
  | _, _ => false

def join : Value → List Value → Answer
  | v, [] => .value v
  | .list a, .list b :: r => join (.list (a ++ b)) r
  | .buff a, .buff b :: r => join (.buff (a ++ b)) r
  | .ascii a, .ascii b :: r => join (.ascii (a ++ b)) r
  | .utf8 a, .utf8 b :: r => join (.utf8 (a ++ b)) r
  | _, _ => .illTyped

def principalCode : Principal → Nat
  | .standard c => c
  | .contract c _ => c

/-- Strings compare by code point, one character after the other. -/
def codePoints (s : String) : List Nat := s.toList.map Char.toNat

def Value.ofOption : Option Value → Value
  | Option.some v => .some v
  | Option.none => .none

/-! ## Serialization, as consensus defines it (SIP-005) -/

def stringBytes (s : String) : List Nat := s.toUTF8.toList.map UInt8.toNat
def withLength (bs : List Nat) : List Nat := Hash.toBytesBE 4 bs.length ++ bs

def Principal.serialize : Principal → List Nat
  | .standard c => 5 :: Hash.toBytesBE 21 c
  | .contract c n => 6 :: Hash.toBytesBE 21 c ++ [(stringBytes n).length] ++ stringBytes n

mutual
def Value.serialize : Value → List Nat
  | .int i => 0 :: Hash.toBytesBE 16 (bits i)
  | .uint n => 1 :: Hash.toBytesBE 16 n
  | .buff b => 2 :: withLength b
  | .bool true => [3]
  | .bool false => [4]
  | .principal p => p.serialize
  | .ok v => 7 :: v.serialize
  | .err v => 8 :: v.serialize
  | .none => [9]
  | .some v => 10 :: v.serialize
  | .list vs => 11 :: Hash.toBytesBE 4 vs.length ++ serializeAll vs
  | .tuple fs => 12 :: Hash.toBytesBE 4 fs.length ++ serializeFields fs
  | .ascii s => 13 :: withLength (stringBytes s)
  | .utf8 s => 14 :: withLength (stringBytes s)
def serializeAll : List Value → List Nat
  | [] => []
  | v :: vs => v.serialize ++ serializeAll vs
def serializeFields : List (String × Value) → List Nat
  | [] => []
  | (n, v) :: fs => (stringBytes n).length :: stringBytes n ++ v.serialize ++ serializeFields fs
end

/-- The longest buffer that `to-consensus-buff?` can return: a value takes at most 1,048,576 bytes, and the buffer's length
and `some` take 5 of them. -/
def maxBuff : Nat := 1048571

/-! ## All of them -/

/-- What a hash is taken of: a buffer, or the 16 bytes of a number, lowest first. -/
def hashInput : Value → Option (List Nat)
  | .buff b => some b
  | .uint n => some (Hash.toBytesLE 16 n)
  | .int i => some (Hash.toBytesLE 16 (bits i))
  | _ => none

def hashWith (f : List Nat → List Nat) (v : Value) : Answer :=
  match hashInput v with
  | some b => .value (.buff (f b))
  | none => .illTyped

/-- The 0–2 of `principal-construct?`'s error, and the principal if only its network is wrong. -/
def constructError (code : Nat) (p : Value) : Answer := .value (.err (.tuple [("error_code", .uint code), ("value", p)]))

def Value.toAscii : Value → Option Value
  | .int i => Option.some (.ok (.ascii (toString i)))
  | .uint n => Option.some (.ok (.ascii ("u" ++ toString n)))
  | .bool b => Option.some (.ok (.ascii (if b = true then "true" else "false")))
  | .principal p => Option.some (.ok (.ascii p.text))
  | .buff b => Option.some (.ok (.ascii ("0x" ++ String.ofList (b.flatMap fun b => [Nat.digitChar (b / 16), Nat.digitChar (b % 16)]))))
  | .utf8 s => Option.some (if (codePoints s).all asciiByte = true then .ok (.ascii s) else .err (.uint 1))
  | _ => Option.none

def optResp (r : Option Value) : Answer := .value (match r with | some v => .ok v | none => .err (.uint 1))

def evalPure (o : PureOp) (args : List Value) : Answer :=
  match o, args with
  | .toInt, [.uint n] => if n < 2 ^ 127 then .value (.int n) else .error .overflow
  | .toUint, [.int i] => if 0 ≤ i then .value (.uint i.toNat) else .error .underflow
  | .bitAnd, v :: r => bitwise (· &&& ·) v r
  | .bitOr, v :: r => bitwise (· ||| ·) v r
  | .bitXor, v :: r => bitwise (· ^^^ ·) v r
  | .bitNot, [.uint n] => .value (.uint (maxUint - n))
  | .bitNot, [.int i] => .value (.int (-i - 1))
  -- shifts are by at most 127: the VM drops the higher bits of the distance
  | .shiftLeft, [.uint a, .uint n] => .value (.uint (a * 2 ^ (n % 128) % 2 ^ 128))
  | .shiftLeft, [.int a, .uint n] => .value (.int (ofBits (bits a * 2 ^ (n % 128) % 2 ^ 128)))
  | .shiftRight, [.uint a, .uint n] => .value (.uint (a / 2 ^ (n % 128)))
  | .shiftRight, [.int a, .uint n] => .value (.int (a / 2 ^ (n % 128)))
  | .sqrti, [.uint n] => .value (.uint (Hash.root 2 n 64 0))
  | .sqrti, [.int i] => if 0 ≤ i then .value (.int (Hash.root 2 i.toNat 64 0)) else .error .arithmetic
  | .log2, [.uint n] => if n = 0 then .error .arithmetic else .value (.uint n.log2)
  | .log2, [.int i] => if i ≤ 0 then .error .arithmetic else .value (.int i.toNat.log2)
  | .intToAscii, [.uint n] => .value (.ascii (toString n))
  | .intToAscii, [.int i] => .value (.ascii (toString i))
  | .intToUtf8, [.uint n] => .value (.utf8 (toString n))
  | .intToUtf8, [.int i] => .value (.utf8 (toString i))
  | .stringToInt, [.ascii s] | .stringToInt, [.utf8 s] => .value (readInt s.toList)
  | .stringToUint, [.ascii s] | .stringToUint, [.utf8 s] => .value (readUint s.toList)
  -- the type checker allows at most 16 bytes; a shorter buffer is filled up with zeros
  | .buffToUintLe, [.buff b] => if b.length ≤ 16 then .value (.uint (Hash.ofBytesLE b)) else .illTyped
  | .buffToIntBe, [.buff b] => if b.length ≤ 16 then .value (.int (ofBits (Hash.ofBytesBE b))) else .illTyped
  | .buffToIntLe, [.buff b] => if b.length ≤ 16 then .value (.int (ofBits (Hash.ofBytesLE b))) else .illTyped
  | .toConsensus, [v] => .value (if v.serialize.length ≤ maxBuff then .some (.buff v.serialize) else .none)
  | .append, [.list vs, v] => .value (.list (vs ++ [v]))
  | .concat, v :: r => join v r
  | .asMaxLen, [v, .uint n] => match v.items with
    | some vs => .value (if vs.length ≤ n then .some v else .none)
    | none => .illTyped
  | .elementAt, [v, .uint i] => match v.items with
    | some vs => .value (.ofOption vs[i]?)
    | none => .illTyped
  | .indexOf, [v, x] => match v.items with
    | some vs => .value (.ofOption ((vs.findIdx? fun y => decide (y = x)).map .uint))
    | none => .illTyped
  -- an empty piece from the very end counts as out of range
  | .slice, [v, .uint i, .uint j] => match v.items with
    | some vs => .value (if i < vs.length ∧ j ≤ vs.length ∧ i ≤ j then .some (v.ofItems ((vs.drop i).take (j - i))) else .none)
    | none => .illTyped
  | .replaceAt, [v, .uint i, x] => match v.items with
    | some vs =>
      match v with
      -- the VM first checks `x` against the list's type, which values here don't carry. It fits if it always has the same size or
      -- an item is like it; otherwise the model has no answer
      | .list _ => if x.fixed || vs.any (·.within x) then .value (if i < vs.length then .some (.list (vs.set i x)) else .none)
        else .noAnswer "`replace-at?` with an item unlike those in the list"
      | _ => if i < vs.length then if v.holds x = true then .value (.some (v.ofItems (vs.set i x))) else .error .check
        else .value .none
    | none => .illTyped
  | .sha256, [v] => hashWith Hash.sha256 v
  | .sha512, [v] => hashWith Hash.sha512 v
  | .sha512t256, [v] => hashWith Hash.sha512t256 v
  | .hash160, [v] => hashWith Hash.hash160 v
  | .keccak256, [v] => hashWith Hash.keccak256 v
  | .toAscii, [v] => match v.toAscii with
    | some r => .value r
    | none => .illTyped
  | .fromConsensus t, [.buff b] => match t.decode b with
    | some r => if r.clear = true then .value (.some r.value) else .noAnswer "`from-consensus-buff?` for an unusual encoding"
    | none => .value .none
  | .sized n, [.buff b] => if b.length = n then .value (.buff b) else if b.length < n then .error .check else .illTyped
  | .tokenName, [.ascii t] => if isTokenName t = true then .value (.ascii t) else .error .badName
  | .aContract, [.principal (.contract a n)] => .value (.principal (.contract a n))
  | .aContract, [.principal _] => .error .check
  | .signed k1, [.buff b] =>
    if k1 = true then if b.length ≤ 65 then .value (.bool (decide (64 ≤ b.length ∧ b.getD 64 0 ≤ 3))) else .illTyped
    else if b.length ≤ 64 then .value (.bool (decide (b.length = 64))) else .illTyped
  | .k1Recover, [.buff m, .buff sig] =>
    if 32 < m.length ∨ 65 < sig.length then .illTyped
    else if m.length < 32 then .error .check
    else if sig.length < 65 ∨ 3 < sig.getD 64 0 then .value (.err (.uint 2))
    else optResp ((Curves.k1Recover m sig).map .buff)
  | .k1Verify, [.buff m, .buff sig, .buff k] => .value (.bool (Curves.k1Verify m sig k))
  | .r1Verify again, [.buff m, .buff sig, .buff k] => .value (.bool (Curves.r1Verify (if again = true then Hash.sha256 m else m) sig k))
  | .k1Decompress, [.buff k] =>
    if 33 < k.length then .illTyped else if k.length < 33 then .error .check else optResp ((Curves.k1Decompress k).map .buff)
  | .edVerify, [.buff m, .buff sig, .buff k] =>
    if 64 < sig.length ∨ 32 < k.length then .illTyped
    else if sig.length < 64 ∨ k.length < 32 then .error .check
    else .value (.bool (Curves.edVerify m sig k))
  | .merkleProof, [.buff leaf, .buff root, .uint i, .uint n, .list sibs] =>
    if 32 < leaf.length ∨ 32 < root.length then .illTyped
    else if leaf.length < 32 ∨ root.length < 32 then .error .check
    else match sibs.mapM fun | .buff b => some b | _ => none with
      | some sibs => .value (.bool (Bitcoin.merkle leaf root i n sibs))
      | none => .illTyped
  | .bitcoinOutput, [.buff tx, .uint i] => .value (match Bitcoin.txOutput tx i with
    | .found a s id => .ok (.tuple [("amount", .uint a), ("script", .buff s), ("txid", .buff id)])
    | .error c => .err (.uint c))
  | .principalOf version, [.buff k] =>
    if 33 < k.length then .illTyped else if k.length < 33 then .error .check
    else optResp (if Curves.k1Valid k = true then some (.principal (.standard (version * 2 ^ 160 + Hash.ofBytesBE (Hash.hash160 k)))) else none)
  | .isStandard versions, [.principal p] => .value (.bool (decide (principalCode p / 2 ^ 160 ∈ versions)))
  | .destruct versions, [.principal p] =>
    let code := principalCode p
    let t : Value := .tuple [("hash-bytes", .buff (Hash.toBytesBE 20 (code % 2 ^ 160))),
      ("name", match p with | .contract _ n => .some (.ascii n) | .standard _ => .none), ("version", .buff [code / 2 ^ 160])]
    .value (if code / 2 ^ 160 ∈ versions then .ok t else .err t)
  | .construct versions, .buff v :: .buff h :: name =>
    if 1 < v.length ∨ 20 < h.length then .illTyped else
    match v with
    | [] => constructError 1 .none
    | v :: _ =>
      if 32 ≤ v ∨ h.length < 20 then constructError 1 .none else
      let code := v * 2 ^ 160 + Hash.ofBytesBE h
      let made (p : Principal) := if v ∈ versions then .value (.ok (.principal p)) else constructError 0 (.some (.principal p))
      match name with
      | [] => made (.standard code)
      | [.ascii n] => if 40 < n.length then .illTyped else if contractName n.toList = true then made (.contract code n) else constructError 2 .none
      | _ => .illTyped
  | .refused, [] => .error .check
  | _, _ => .illTyped

end Clarity
