import Clarity.Syntax
import Clarity.Hash

/-!
# Reading serialized values, and names of accounts

`from-consensus-buff?` is given a type, which `Shape` holds. The VM drops the fields of a tuple that its type doesn't have, once
it has read them. What it does with some of those isn't followed here (see `Read.clear`).
-/
namespace Clarity
open Hash (ofBytesBE toBytesBE)

/-! ## Names -/

/-- What the VM allows in an ASCII string. -/
def asciiByte (b : Nat) : Bool := decide (32 ≤ b ∧ b ≤ 126) || b == 9 || b == 10 || b == 12 || b == 13

def ofAscii (bs : List Nat) : String := String.ofList (bs.map Char.ofNat)

/-- A contract's name, of at most 40 characters. -/
def contractName (cs : List Char) : Bool :=
  decide (cs.length ≤ 40) && (cs == "__transient".toList || match cs with
    | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c == '-' || c == '_'
    | [] => false)

/-- The name of a tuple's field. -/
def fieldName (cs : List Char) : Bool :=
  decide (cs.length ≤ 128) && match cs with
    | c :: cs => c.isAlpha && cs.all (fun c => c.isAlphanum || "-_!?+<>=/*".contains c) ||
      ["-", "+", "=", "/", "*", "<", ">", "<=", ">="].contains (String.ofList (c :: cs))
    | [] => false

/-! ## Addresses, as text -/

def c32Chars : List Char := "0123456789ABCDEFGHJKMNPQRSTVWXYZ".toList

/-- `n` in base 32. -/
def c32 (n : Nat) : List Char :=
  (List.range (if n = 0 then 0 else n.log2 / 5 + 1)).reverse.map fun i => c32Chars.getD (n / 32 ^ i % 32) '0'

/-- `S`, the version, and the hash with a checksum. Each leading zero byte counts as one zero. -/
def addressText (code : Nat) : String :=
  let bytes := toBytesBE 21 code
  let body := bytes.drop 1 ++ (Hash.sha256 (Hash.sha256 bytes)).take 4
  String.ofList ('S' :: c32Chars.getD (bytes.headD 0) '0' :: (body.takeWhile (· = 0)).map (fun _ => '0') ++ c32 (ofBytesBE body))

def Principal.text : Principal → String
  | .standard c => addressText c
  | .contract c n => addressText c ++ "." ++ n

/-! ## Reading -/

structure Read where
  value : Value
  rest : List Nat
  /-- False if the VM may refuse a field that the type doesn't have, and that was dropped, for reasons that aren't modelled. -/
  clear : Bool := true

def takeBytes (n : Nat) (bs : List Nat) : Option (List Nat × List Nat) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

def readNat (n : Nat) (bs : List Nat) : Option (Nat × List Nat) := (takeBytes n bs).map fun (a, r) => (ofBytesBE a, r)

/-- Bytes after their number, which takes `size` bytes. -/
def readBytes (size : Nat) (bs : List Nat) : Option (List Nat × List Nat) := do
  let (n, bs) ← readNat size bs
  takeBytes n bs

def readPrincipal (named : Bool) (bs : List Nat) : Option (Principal × List Nat) := do
  let (code, bs) ← readNat 21 bs
  if 32 * 2 ^ 160 ≤ code then none
  if named then
    let (n, bs) ← readBytes 1 bs
    let n := n.map Char.ofNat
    if contractName n then some (.contract code (String.ofList n), bs) else none
  else some (.standard code, bs)

def readAscii (bs : List Nat) : Option (String × List Nat) := do
  let (s, bs) ← readBytes 4 bs
  if s.all asciiByte then some (ofAscii s, bs) else none

def readUtf8 (bs : List Nat) : Option (String × List Nat) := do
  let (s, bs) ← readBytes 4 bs
  return (← String.fromUTF8? (ByteArray.mk (s.map UInt8.ofNat).toArray), bs)

def signed (n : Nat) : Int := if n < 2 ^ 127 then n else (n : Int) - 2 ^ 128

/-- The values of a list, one after the other. -/
def readTimes (read : List Nat → Option Read) : Nat → List Nat → Option (List Value × List Nat × Bool)
  | 0, bs => some ([], bs, true)
  | n + 1, bs => do
    let r ← read bs
    let (vs, bs, clear) ← readTimes read n r.rest
    return (r.value :: vs, bs, r.clear && clear)

/-- The fields of a tuple. `read` gives none in the first place if the name is unknown to the type. -/
def readFields (read : String → List Nat → Option (Bool × Read)) : Nat → List Nat → Option (List (String × Value) × List Nat × Bool)
  | 0, bs => some ([], bs, true)
  | n + 1, bs => do
    let (name, bs) ← readBytes 1 bs
    let name := name.map Char.ofNat
    if !fieldName name then none
    let (keep, r) ← read (String.ofList name) bs
    let (fs, bs, clear) ← readFields read n r.rest
    return (if keep then (String.ofList name, r.value) :: fs else fs, bs, r.clear && clear)

mutual
/-- Certainly the same type, lengths included. -/
def Value.alike : Value → Value → Bool
  | .uint _, .uint _ | .int _, .int _ | .bool _, .bool _ | .principal _, .principal _ | .none, .none => true
  | .buff a, .buff b => a.length == b.length
  | .ascii a, .ascii b | .utf8 a, .utf8 b => a.length == b.length
  | .some a, .some b | .ok a, .ok b | .err a, .err b => a.alike b
  | .tuple a, .tuple b => alikeFields a b
  | .list a, .list b => alikeItems a b
  | _, _ => false
def alikeFields : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (n, a) :: as, (m, b) :: bs => n == m && a.alike b && alikeFields as bs
  | _, _ => false
def alikeItems : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => a.alike b && alikeItems as bs
  | _, _ => false
end

/-- Read a value of any type, no deeper than `depth`. -/
def readAny : (depth : Nat) → List Nat → Option Read
  | 0, _ => none
  | depth + 1, bs => do
    let tag :: bs := bs | none
    let wrap (f : Value → Value) : Option Read := (readAny depth bs).map fun r => { r with value := f r.value }
    match tag with
    | 0 => (readNat 16 bs).map fun (n, r) => ⟨.int (signed n), r, true⟩
    | 1 => (readNat 16 bs).map fun (n, r) => ⟨.uint n, r, true⟩
    | 2 => (readBytes 4 bs).map fun (b, r) => ⟨.buff b, r, true⟩
    | 3 => some ⟨.bool true, bs, true⟩
    | 4 => some ⟨.bool false, bs, true⟩
    | 5 => (readPrincipal false bs).map fun (p, r) => ⟨.principal p, r, true⟩
    | 6 => (readPrincipal true bs).map fun (p, r) => ⟨.principal p, r, true⟩
    | 7 => wrap .ok
    | 8 => wrap .err
    | 9 => some ⟨.none, bs, true⟩
    | 10 => wrap .some
    | 11 => do
      let (n, bs) ← readNat 4 bs
      let (vs, bs, clear) ← readTimes (readAny depth) n bs
      -- the VM works out a type for the list, which fails for items that don't go together
      return ⟨.list vs, bs, clear && vs.all fun v => (vs.headD v).alike v⟩
    | 12 => do
      let (n, bs) ← readNat 4 bs
      let (fs, bs, clear) ← readFields (fun _ bs => (readAny depth bs).map (true, ·)) n bs
      if n = 0 ∨ (fs.map (·.1)).eraseDups.length ≠ n then none
      return ⟨.tuple fs, bs, clear⟩
    | 13 => (readAscii bs).map fun (s, r) => ⟨.ascii s, r, true⟩
    | 14 => (readUtf8 bs).map fun (s, r) => ⟨.utf8 s, r, true⟩
    | _ => none

/-- The names of a tuple's fields. -/
def Shape.names : Shape → List String
  | .field n _ rest => n :: rest.names
  | _ => []

/-- Put fields in the order of the type's, which is sorted. -/
def Shape.sort (fs : List (String × Value)) : Shape → List (String × Value)
  | .field n _ rest => match lookup fs n with
    | some v => (n, v) :: rest.sort fs
    | none => rest.sort fs
  | _ => []

mutual
/-- Read a value of this type, no deeper than `depth`. -/
def Shape.read : Shape → (depth : Nat) → List Nat → Option Read
  | _, 0, _ => none
  | _, _, [] => none
  | .uint, _, 1 :: bs => (readNat 16 bs).map fun (n, r) => ⟨.uint n, r, true⟩
  | .int, _, 0 :: bs => (readNat 16 bs).map fun (n, r) => ⟨.int (signed n), r, true⟩
  | .bool, _, 3 :: bs => some ⟨.bool true, bs, true⟩
  | .bool, _, 4 :: bs => some ⟨.bool false, bs, true⟩
  | .principal, _, 5 :: bs => (readPrincipal false bs).map fun (p, r) => ⟨.principal p, r, true⟩
  | .principal, _, 6 :: bs => (readPrincipal true bs).map fun (p, r) => ⟨.principal p, r, true⟩
  | .buff max, _, 2 :: bs => do
    let (b, r) ← readBytes 4 bs
    if b.length ≤ max then some ⟨.buff b, r, true⟩ else none
  | .ascii max, _, 13 :: bs => do
    let (s, r) ← readAscii bs
    if s.length ≤ max then some ⟨.ascii s, r, true⟩ else none
  | .utf8 max, _, 14 :: bs => do
    let (s, r) ← readUtf8 bs
    if s.length ≤ max then some ⟨.utf8 s, r, true⟩ else none
  | .opt _, _, 9 :: bs => some ⟨.none, bs, true⟩
  | .opt t, d + 1, 10 :: bs => (t.read d bs).map fun r => { r with value := .some r.value }
  | .resp t _, d + 1, 7 :: bs => (t.read d bs).map fun r => { r with value := .ok r.value }
  | .resp _ t, d + 1, 8 :: bs => (t.read d bs).map fun r => { r with value := .err r.value }
  | .list max t, d + 1, 11 :: bs => do
    let (n, bs) ← readNat 4 bs
    if max < n then none
    let (vs, bs, clear) ← readTimes (t.read d) n bs
    return ⟨.list vs, bs, clear⟩
  | .field name t rest, d + 1, 12 :: bs => do
    let names := name :: rest.names
    let (n, bs) ← readNat 4 bs
    let (fs, bs, clear) ← readFields (fun n bs => if n = name then (t.read d bs).map (true, ·) else rest.readField n d bs) n bs
    -- every field once
    if fs.length ≠ names.length ∨ names.any fun n => (lookup fs n).isNone then none
    return ⟨.tuple (Shape.sort fs (.field name t rest)), bs, clear⟩
  | _, _, _ => none
/-- Read the value of the field with this name, and say whether the type has it. -/
def Shape.readField : Shape → String → (depth : Nat) → List Nat → Option (Bool × Read)
  | .field name t rest, n, d, bs => if n = name then (t.read d bs).map (true, ·) else rest.readField n d bs
  | _, _, d, bs => (readAny d bs).map fun r => (false, { r with clear := r.clear && decide (bs.length ≤ r.rest.length + 100000) })
end

/-- The whole of `bs`, read as a value of this type. -/
def Shape.decode (t : Shape) (bs : List Nat) : Option Read :=
  match t.read 32 bs with
  | some r => if r.rest = [] then some r else none
  | none => none

attribute [irreducible] Principal.text

end Clarity
