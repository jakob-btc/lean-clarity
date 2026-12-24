/-!
# Hash functions

The five hashes that Clarity has, on lists of bytes. Proofs should treat them as black boxes (they are irreducible below):
nothing here says that a hash is hard to invert or that two inputs never collide. A theorem that needs that has to assume it.

The SHA-2 round constants are computed from their definition: the first bits of the fractional parts of the square and cube roots
of the first primes.
-/
namespace Clarity.Hash

/-- Big-endian bytes of `x`, in `n` bytes. -/
def toBytesBE (n x : Nat) : List Nat := (List.range n).map fun i => x >>> (8 * (n - 1 - i)) % 256
def toBytesLE (n x : Nat) : List Nat := (List.range n).map fun i => x >>> (8 * i) % 256
def ofBytesBE (bs : List Nat) : Nat := bs.foldl (256 * · + ·) 0
def ofBytesLE (bs : List Nat) : Nat := bs.foldr (fun b n => b + 256 * n) 0

/-- Split into `n` pieces of `size` items. -/
def pieces {α : Type} (size : Nat) : (n : Nat) → List α → List (List α)
  | 0, _ => []
  | n + 1, l => l.take size :: pieces size n (l.drop size)

/-- Rotate a `w`-bit word left. -/
def rotl (w x n : Nat) : Nat := (x <<< (n % w) ||| x >>> (w - n % w)) % 2 ^ w

/-- Append `mark`, zeros and the length in bits, to fill whole blocks (Merkle–Damgård padding). -/
def pad (block lenBytes : Nat) (len : Nat → Nat → List Nat) (m : List Nat) : List Nat :=
  let zeros := (2 * block - (m.length + 1 + lenBytes) % block) % block
  m ++ [0x80] ++ List.replicate zeros 0 ++ len lenBytes (8 * m.length)

/-! ## SHA-2 -/

def isPrime (n : Nat) : Bool := n ≥ 2 && (List.range n).all fun d => d < 2 || n % d ≠ 0
def primes : List Nat := (List.range 410).filter isPrime

/-- The largest `r < 2 ^ bits` with `r ^ k ≤ n`. -/
def root (k n : Nat) : (bits : Nat) → (r : Nat) → Nat
  | 0, r => r
  | b + 1, r => root k n b (if (r + 2 ^ b) ^ k ≤ n then r + 2 ^ b else r)

/-- The first 64 bits after the point of the `k`-th root of `p`. -/
def rootBits (k p : Nat) : Nat := root k (p * 2 ^ (64 * k)) 69 0 % 2 ^ 64

structure Sha2 where
  /-- Word size in bits; a block is 16 words. -/
  w : Nat
  rounds : Nat
  /-- Two rotations and a shift, for the message schedule. -/
  s0 : Nat × Nat × Nat
  s1 : Nat × Nat × Nat
  /-- Three rotations, for the rounds. -/
  S0 : Nat × Nat × Nat
  S1 : Nat × Nat × Nat

namespace Sha2
def small (c : Sha2) (r : Nat × Nat × Nat) (x : Nat) : Nat := rotl c.w x (c.w - r.1) ^^^ rotl c.w x (c.w - r.2.1) ^^^ x >>> r.2.2
def big (c : Sha2) (r : Nat × Nat × Nat) (x : Nat) : Nat :=
  rotl c.w x (c.w - r.1) ^^^ rotl c.w x (c.w - r.2.1) ^^^ rotl c.w x (c.w - r.2.2)

def schedule (c : Sha2) (block : List Nat) : List Nat :=
  ((List.range' 16 (c.rounds - 16)).foldl (init := ((pieces (c.w / 8) 16 block).map ofBytesBE).toArray) fun ws t =>
    ws.push ((c.small c.s1 ws[t - 2]! + ws[t - 7]! + c.small c.s0 ws[t - 15]! + ws[t - 16]!) % 2 ^ c.w)).toList

def round (c : Sha2) : List Nat → Nat × Nat → List Nat
  | [a, b, cc, d, e, f, g, h], (k, w) =>
    let t1 := h + c.big c.S1 e + (e &&& f ^^^ (2 ^ c.w - 1 - e) &&& g) + k + w
    let t2 := c.big c.S0 a + (a &&& b ^^^ a &&& cc ^^^ b &&& cc)
    [(t1 + t2) % 2 ^ c.w, a, b, cc, (d + t1) % 2 ^ c.w, e, f, g]
  | s, _ => s

def run (c : Sha2) (ks init : List Nat) (m : List Nat) : List Nat :=
  let m := pad (2 * c.w) (c.w / 4) toBytesBE m
  let out := (pieces (2 * c.w) (m.length / (2 * c.w)) m).foldl (init := init) fun s block =>
    List.zipWith (fun a b => (a + b) % 2 ^ c.w) s ((ks.zip (c.schedule block)).foldl c.round s)
  out.flatMap (toBytesBE (c.w / 8))
end Sha2

def sha256Params : Sha2 := ⟨32, 64, (7, 18, 3), (17, 19, 10), (2, 13, 22), (6, 11, 25)⟩
def sha512Params : Sha2 := ⟨64, 80, (1, 8, 7), (19, 61, 6), (28, 34, 39), (14, 18, 41)⟩
def sha512Keys : List Nat := primes.map (rootBits 3)
def sha256Keys : List Nat := (sha512Keys.take 64).map (· >>> 32)
def sha512Init : List Nat := (primes.take 8).map (rootBits 2)
def sha256Init : List Nat := sha512Init.map (· >>> 32)
/-- As the standard defines it: SHA-512 with a changed start, of the name of the hash. -/
def sha512t256Init : List Nat :=
  (pieces 8 8 (sha512Params.run sha512Keys (sha512Init.map (· ^^^ 0xa5a5a5a5a5a5a5a5)) ("SHA-512/256".toList.map Char.toNat))).map ofBytesBE

def sha256 : List Nat → List Nat := sha256Params.run sha256Keys sha256Init
def sha512 : List Nat → List Nat := sha512Params.run sha512Keys sha512Init
def sha512t256 (m : List Nat) : List Nat := (sha512Params.run sha512Keys sha512t256Init m).take 32

/-! ## RIPEMD-160 -/

/-- The order in which each round reads the message words, for the two lines. -/
def ripemdOrder : List (List Nat × List Nat) :=
  let next (l : List Nat) := l.map fun i => [7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8][i]!
  let start := List.range 16
  (List.range 5).map fun j => (Nat.repeat next j start, Nat.repeat next j (start.map fun i => (9 * i + 5) % 16))

/-- How far to rotate, by round and by message word. -/
def ripemdShifts : List (List Nat) := [
  [11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8],
  [12, 13, 11, 15, 6, 9, 9, 7, 12, 15, 11, 13, 7, 8, 7, 7],
  [13, 15, 14, 11, 7, 7, 6, 8, 13, 14, 13, 12, 5, 5, 6, 9],
  [14, 11, 12, 14, 8, 6, 5, 5, 15, 12, 15, 14, 9, 9, 8, 6],
  [15, 12, 13, 13, 9, 5, 8, 6, 14, 11, 12, 11, 8, 6, 5, 5]]

def ripemdMix (j x y z : Nat) : Nat :=
  let no (a : Nat) := 2 ^ 32 - 1 - a
  match j with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| (no x &&& z)
  | 2 => (x ||| no y) ^^^ z
  | 3 => (x &&& z) ||| (y &&& no z)
  | _ => x ^^^ (y ||| no z)

/-- One of the two lines: `(mix, constant, order, shifts)` for each round. -/
def ripemdLine (ws : Array Nat) (rounds : List (Nat × Nat × List Nat × List Nat)) (s : List Nat) : List Nat :=
  rounds.foldl (init := s) fun s (j, k, order, shifts) => order.foldl (init := s) fun s i => match s with
    | [a, b, c, d, e] => [e, (rotl 32 ((a + ripemdMix j b c d + ws[i]! + k) % 2 ^ 32) shifts[i]! + e) % 2 ^ 32, b, rotl 32 c 10, d]
    | s => s

def ripemd160 (m : List Nat) : List Nat :=
  let m := pad 64 8 toBytesLE m
  let left := [0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]
  let right := [0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0]
  let line (js ks : List Nat) (orders : List (List Nat)) := js.zip (ks.zip (orders.zip ripemdShifts))
  let l := line [0, 1, 2, 3, 4] left (ripemdOrder.map (·.1))
  let r := line [4, 3, 2, 1, 0] right (ripemdOrder.map (·.2))
  let out := (pieces 64 (m.length / 64) m).foldl (init := [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]) fun s block =>
    let ws := ((pieces 4 16 block).map ofBytesLE).toArray
    match s, ripemdLine ws l s, ripemdLine ws r s with
    | [h0, h1, h2, h3, h4], [a, b, c, d, e], [a', b', c', d', e'] =>
      [h1 + c + d', h2 + d + e', h3 + e + a', h4 + a + b', h0 + b + c'].map (· % 2 ^ 32)
    | s, _, _ => s
  out.flatMap (toBytesLE 4)

def hash160 (m : List Nat) : List Nat := ripemd160 (sha256 m)

/-! ## Keccak-256, with the padding from before SHA-3 -/

def keccakConstants : List Nat := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Rotation of lane `x + 5 * y`. -/
def keccakShifts : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def keccakRound (a : Array Nat) (rc : Nat) : Array Nat :=
  let lanes (f : Nat → Nat → Nat) : Array Nat := ((List.range 25).map fun i => f (i % 5) (i / 5)).toArray
  let at_ (a : Array Nat) (x y : Nat) := a[x % 5 + 5 * (y % 5)]!
  let c := ((List.range 5).map fun x => at_ a x 0 ^^^ at_ a x 1 ^^^ at_ a x 2 ^^^ at_ a x 3 ^^^ at_ a x 4).toArray
  let a := lanes fun x y => at_ a x y ^^^ c[(x + 4) % 5]! ^^^ rotl 64 c[(x + 1) % 5]! 1
  -- lane (x, y) moves to (y, 2x + 3y); read backwards
  let b := lanes fun x y => let from_ := x + 3 * y; rotl 64 (at_ a from_ x) keccakShifts[from_ % 5 + 5 * x]!
  let a := lanes fun x y => at_ b x y ^^^ ((2 ^ 64 - 1 - at_ b (x + 1) y) &&& at_ b (x + 2) y)
  a.set! 0 (a[0]! ^^^ rc)

def keccak256 (m : List Nat) : List Nat :=
  let gap := 136 - m.length % 136
  let m := m ++ (if gap = 1 then [0x81] else [0x01] ++ List.replicate (gap - 2) 0 ++ [0x80])
  let out := (pieces 136 (m.length / 136) m).foldl (init := Array.replicate 25 0) fun a block =>
    let ws := ((pieces 8 17 block).map ofBytesLE).toArray
    keccakConstants.foldl keccakRound ((List.range 25).map fun i => a[i]! ^^^ ws.getD i 0).toArray
  (out.toList.take 4).flatMap (toBytesLE 8)

attribute [irreducible] sha256 sha512 sha512t256 hash160 keccak256

/-! Published test values. `scripts/compare.sh` checks many more against the VM. -/
section
def hex (bs : List Nat) : Nat := ofBytesBE bs
def abc : List Nat := [97, 98, 99]
#guard hex (sha256 abc) = 0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
#guard hex (sha512 abc) = 0xddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f
#guard hex (sha512t256 abc) = 0x53048e2681941ef99b2e29b76b4c7dabe4c2d0c634fc6d46e0e2f13107e7af23
#guard hex (ripemd160 abc) = 0x8eb208f7e05d987a9b044a8e98c6b087f15a0bfc
#guard hex (keccak256 []) = 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
#guard hex (keccak256 abc) = 0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45
end

end Clarity.Hash
