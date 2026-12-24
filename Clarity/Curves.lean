import Clarity.Hash

/-!
# Signatures

ECDSA on secp256k1 and secp256r1, and Ed25519, as the official VM checks them. Like the hashes, these are black boxes to proofs:
nothing here says that a signature is hard to forge. A theorem that needs that has to assume it.
-/
namespace Clarity.Curves
open Hash (ofBytesBE toBytesBE ofBytesLE toBytesLE)

/-- `b ^ e % m`, by squaring. -/
def powMod (m b e : Nat) : Nat :=
  (List.range e.log2.succ).foldr (init := 1 % m) fun i r => let r := r * r % m; if e.testBit i then r * b % m else r

/-- The inverse modulo a prime. -/
def inv (m a : Nat) : Nat := powMod m a (m - 2)

/-! ## `y² = x³ + a x + b` -/

/-- Both primes `p` here leave 3 when divided by 4. The generator `(gx, gy)` has order `n`. -/
structure Curve where
  p : Nat
  a : Nat
  b : Nat
  n : Nat
  gx : Nat
  gy : Nat

/-- `(x, y, z)` stands for `(x / z², y / z³)`, and `z = 0` for the point at infinity. -/
abbrev Point := Nat × Nat × Nat

namespace Curve
variable (c : Curve)

def neg (x : Nat) : Nat := (c.p - x % c.p) % c.p

def double : Point → Point
  | (x, y, z) =>
    let p := c.p
    let yy := y * y % p
    let s := 4 * x * yy % p
    let zz := z * z % p
    let m := (3 * x * x + c.a * (zz * zz % p)) % p
    let x' := (m * m + c.neg (2 * s)) % p
    (x', (m * (s + c.neg x') + c.neg (8 * (yy * yy % p))) % p, 2 * y * z % p)

def add : Point → Point → Point
  | (x₁, y₁, z₁), (x₂, y₂, z₂) =>
    if z₁ = 0 then (x₂, y₂, z₂) else if z₂ = 0 then (x₁, y₁, z₁) else
    let p := c.p
    let zz₁ := z₁ * z₁ % p
    let zz₂ := z₂ * z₂ % p
    let u₁ := x₁ * zz₂ % p
    let u₂ := x₂ * zz₁ % p
    let s₁ := y₁ * (zz₂ * z₂ % p) % p
    let s₂ := y₂ * (zz₁ * z₁ % p) % p
    if u₁ = u₂ then (if s₁ = s₂ then c.double (x₁, y₁, z₁) else (1, 1, 0)) else
    let h := (u₂ + c.neg u₁) % p
    let r := (s₂ + c.neg s₁) % p
    let hh := h * h % p
    let hhh := h * hh % p
    let v := u₁ * hh % p
    let x := (r * r + c.neg hhh + c.neg (2 * v)) % p
    (x, (r * (v + c.neg x) + c.neg (s₁ * hhh)) % p, h * z₁ * z₂ % p)

def mul (k : Nat) (q : Point) : Point :=
  (List.range k.log2.succ).foldr (init := (1, 1, 0)) fun i r => let r := c.double r; if k.testBit i then c.add r q else r

/-- The coordinates of a point, unless it is the one at infinity. -/
def affine : Point → Option (Nat × Nat)
  | (x, y, z) => if z = 0 then none else
    let i := inv c.p z
    some (x * (i * i % c.p) % c.p, y * (i * i % c.p * i % c.p) % c.p)

/-- The point with this `x` whose `y` is odd or even. -/
def lift (x : Nat) (odd : Bool) : Option (Nat × Nat) :=
  if c.p ≤ x then none else
  let yy := (x * x * x + c.a * x + c.b) % c.p
  let y := powMod c.p yy ((c.p + 1) / 4)
  if y * y % c.p ≠ yy then none
  else if (y % 2 == 1) = odd then some (x, y) else if y = 0 then none else some (x, c.p - y)

/-- Read a compressed public key of 33 bytes. -/
def key : List Nat → Option (Nat × Nat)
  | tag :: x => if x.length ≠ 32 then none else
    if tag = 2 then c.lift (ofBytesBE x) false else if tag = 3 then c.lift (ofBytesBE x) true else none
  | [] => none

def compress : Nat × Nat → List Nat
  | (x, y) => (2 + y % 2) :: toBytesBE 32 x

/-- Is `(r, s)` a signature of the hash `h` by the owner of `q`? -/
def verify (h r s : Nat) (q : Nat × Nat) : Bool :=
  if r = 0 ∨ c.n ≤ r ∨ s = 0 ∨ c.n ≤ s then false else
  let w := inv c.n s
  match c.affine (c.add (c.mul (h * w % c.n) (c.gx, c.gy, 1)) (c.mul (r * w % c.n) (q.1, q.2, 1))) with
  | some (x, _) => x % c.n = r
  | none => false

/-- The key that signed `h` with `(r, s)`. The recovery id says which of up to four points `r` came from. -/
def recover (h r s id : Nat) : Option (Nat × Nat) :=
  if r = 0 ∨ c.n ≤ r ∨ s = 0 ∨ c.n ≤ s ∨ 3 < id then none else do
  let (x, y) ← c.lift (if id < 2 then r else r + c.n) (id % 2 == 1)
  let w := inv c.n r
  c.affine (c.add (c.mul ((c.n - h % c.n) * w % c.n) (c.gx, c.gy, 1)) (c.mul (s * w % c.n) (x, y, 1)))
end Curve

def k1 : Curve where
  p := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
  a := 0
  b := 7
  n := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
  gx := 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
  gy := 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

def r1 : Curve where
  p := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  a := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  n := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- The two numbers of a signature, 32 bytes each. -/
def halves (sig : List Nat) : Nat × Nat := (ofBytesBE (sig.take 32), ofBytesBE ((sig.drop 32).take 32))

/-- `secp256k1-recover?`: the compressed key. The signature has 65 bytes, the last being the recovery id. -/
def k1Recover (msg sig : List Nat) : Option (List Nat) :=
  let (r, s) := halves sig
  (k1.recover (ofBytesBE msg) r s (sig.getD 64 4)).map Curve.compress

/-- `secp256k1-verify`, which refuses a signature whose `s` is in the upper half, as Bitcoin does. -/
def k1Verify (msg sig key : List Nat) : Bool :=
  let (r, s) := halves sig
  match k1.key key with
  | some q => decide (s ≤ k1.n / 2) && k1.verify (ofBytesBE msg) r s q
  | none => false

/-- `secp256r1-verify`, for a digest. It takes either `s`. The VM's library also reads a key that starts with 5, which stands for
the smaller `y`. -/
def r1Verify (digest sig key : List Nat) : Bool :=
  let (r, s) := halves sig
  let q := match key with
    | 5 :: x => if x.length ≠ 32 then none else (r1.lift (ofBytesBE x) false).map fun (x, y) => (x, min y (r1.p - y))
    | _ => r1.key key
  match q with
  | some q => r1.verify (ofBytesBE digest) r s q
  | none => false

/-- `secp256k1-decompress?`: the key in 65 bytes. -/
def k1Decompress (key : List Nat) : Option (List Nat) :=
  (k1.key key).map fun (x, y) => 4 :: toBytesBE 32 x ++ toBytesBE 32 y

/-- Is it a valid compressed key? -/
def k1Valid (key : List Nat) : Bool := (k1.key key).isSome

/-! ## Ed25519: `y² - x² = 1 + d x² y²` -/
namespace Ed
def p : Nat := 2 ^ 255 - 19
/-- The order of the generator. -/
def l : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
def d : Nat := (p - 121665) * inv p 121666 % p
/-- A square root of -1. -/
def i : Nat := powMod p 2 ((p - 1) / 4)

/-- `(x, y, z, t)` stands for `(x / z, y / z)`, where `t = x y / z`. -/
abbrev Point := Nat × Nat × Nat × Nat

def zero : Point := (0, 1, 1, 0)

def add : Point → Point → Point
  | (x₁, y₁, z₁, t₁), (x₂, y₂, z₂, t₂) =>
    let a := (y₁ + p - x₁) * (y₂ + p - x₂) % p
    let b := (y₁ + x₁) * (y₂ + x₂) % p
    let c := 2 * t₁ * t₂ % p * d % p
    let e := 2 * z₁ * z₂ % p
    let (f, g, h, k) := (b + p - a, e + p - c, e + c, b + a)
    (f * g % p, h * k % p, g * h % p, f * k % p)

def mul (k : Nat) (q : Point) : Point :=
  (List.range k.log2.succ).foldr (init := zero) fun i r => let r := add r r; if k.testBit i then add r q else r

def same : Point → Point → Bool
  | (x₁, y₁, z₁, _), (x₂, y₂, z₂, _) => x₁ * z₂ % p == x₂ * z₁ % p && y₁ * z₂ % p == y₂ * z₁ % p

/-- Read a point from its `y`, with the sign of `x` in the top bit. -/
def read (bs : List Nat) : Option Point :=
  let n := ofBytesLE bs
  let y := n % 2 ^ 255 % p
  let u := (y * y + p - 1) % p
  let v := (d * (y * y % p) + 1) % p
  let r := u * powMod p v 3 % p * powMod p (u * powMod p v 7 % p) ((p - 5) / 8) % p
  let x := if v * (r * r % p) % p = u then some r else if v * (r * r % p) % p = (p - u) % p then some (r * i % p) else none
  x.map fun x => let x := if x % 2 = n / 2 ^ 255 then x else (p - x) % p; (x, y, 1, x * y % p)

def base : Point := (read (toBytesLE 32 (4 * inv p 5 % p))).getD zero

/-- One of the few points that some small number takes to zero. -/
def small (q : Point) : Bool := same (mul 8 q) zero
end Ed

/-- `ed25519-verify`, by the strict rules: no small points, and `s` below the order. -/
def edVerify (msg sig key : List Nat) : Bool :=
  let s := ofBytesLE (sig.drop 32)
  match Ed.read (sig.take 32), Ed.read key with
  | some r, some a =>
    if Ed.l ≤ s || Ed.small r || Ed.small a then false else
    let k := ofBytesLE (Hash.sha512 (sig.take 32 ++ key ++ msg)) % Ed.l
    Ed.same (Ed.mul s Ed.base) (Ed.add r (Ed.mul k a))
  | _, _ => false

attribute [irreducible] k1Recover k1Verify r1Verify k1Decompress k1Valid edVerify

end Clarity.Curves
