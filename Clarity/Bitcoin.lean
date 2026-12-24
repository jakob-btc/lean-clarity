import Clarity.Hash

/-!
# Bitcoin transactions and Merkle proofs

Hashes are in the order in which SHA-256 gives them, which is the reverse of how they are usually shown.
-/
namespace Clarity.Bitcoin
open Hash (ofBytesLE)

def sha256d (m : List Nat) : List Nat := Hash.sha256 (Hash.sha256 m)

/-- Take `n` bytes, if there are that many. -/
def take (n : Nat) (bs : List Nat) : Option (List Nat × List Nat) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- A number of 1, 3, 5 or 9 bytes. It must be written in the shortest way. -/
def varInt (bs : List Nat) : Option (Nat × List Nat) := do
  let b :: bs := bs | none
  let long (bytes least : Nat) := do
    let (x, bs) ← take bytes bs
    if least ≤ ofBytesLE x then some (ofBytesLE x, bs) else none
  if b = 0xfd then long 2 0xfd else if b = 0xfe then long 4 0x10000 else if b = 0xff then long 8 0x100000000 else some (b, bs)

/-- Bytes after their number. -/
def varBytes (bs : List Nat) : Option (List Nat × List Nat) := do
  let (n, bs) ← varInt bs
  take n bs

def times {α : Type} (read : List Nat → Option (α × List Nat)) : Nat → List Nat → Option (List α × List Nat)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (a, bs) ← read bs
    let (as, bs) ← times read n bs
    return (a :: as, bs)

def many {α : Type} (read : List Nat → Option (α × List Nat)) (bs : List Nat) : Option (List α × List Nat) := do
  let (n, bs) ← varInt bs
  times read n bs

/-- An input: the output it spends, a script, and a sequence number. -/
def input (bs : List Nat) : Option (Unit × List Nat) := do
  let (_, bs) ← take 36 bs
  let (_, bs) ← varBytes bs
  let (_, bs) ← take 4 bs
  return ((), bs)

/-- An output: its amount and script. -/
def output (bs : List Nat) : Option ((Nat × List Nat) × List Nat) := do
  let (a, bs) ← take 8 bs
  let (s, bs) ← varBytes bs
  return ((ofBytesLE a, s), bs)

/-- The outputs of a transaction, and what its id is the hash of: everything but the witnesses. -/
def transaction (tx : List Nat) : Option (List (Nat × List Nat) × List Nat) := do
  let (version, bs) ← take 4 tx
  let (ins, rest) ← many input bs
  if !ins.isEmpty then
    let (outs, bs) ← many output rest
    let (_, []) ← take 4 bs | none
    return (outs, tx)
  -- no inputs: the mark of a transaction with witnesses
  let flag :: bs := rest | none
  if flag = 0 then
    let (_, []) ← take 4 bs | none
    return ([], tx)
  else if flag = 1 then
    let (ins, rest) ← many input bs
    let (outs, rest) ← many output rest
    let core := bs.take (bs.length - rest.length)
    let (witnesses, rest) ← times (many varBytes) ins.length rest
    if !ins.isEmpty && witnesses.all (·.isEmpty) then none
    let (lockTime, []) ← take 4 rest | none
    return (outs, version ++ core ++ lockTime)
  else none

inductive TxOutput where
  | found (amount : Nat) (script txid : List Nat)
  /-- 1: not a transaction. 2: it has no such output. 3: the script is longer than 1024 bytes. -/
  | error (code : Nat)

/-- `get-bitcoin-tx-output?` -/
def txOutput (tx : List Nat) (index : Nat) : TxOutput :=
  if 2 ^ 64 ≤ index then .error 2 else
  match transaction tx with
  | none => .error 1
  | some (outs, core) => match outs[index]? with
    | none => .error 2
    | some (amount, script) => if 1024 < script.length then .error 3 else .found amount script (sha256d core)

/-- Climb from a leaf to the root. A row of odd length ends with a copy of its last node, and only there may a node have itself
beside it. -/
def climb (root : List Nat) : (node : List Nat) → (index row : Nat) → List (List Nat) → Bool
  | node, _, _, [] => decide (node = root)
  | node, index, row, sibling :: rest =>
    let copy : Bool := decide (row ≤ index ||| 1)
    if copy != decide (sibling = node) || copy && (row % 2 == 0 || index != row - 1) then false else
    climb root (sha256d (if index % 2 = 1 then sibling ++ node else node ++ sibling)) (index / 2) ((row + 1) / 2) rest

/-- `verify-merkle-proof`: is `leaf` the transaction at `index` in a block of `count`? The proof has exactly as many steps as a tree of
that size has rows. -/
def merkle (leaf root : List Nat) (index count : Nat) (siblings : List (List Nat)) : Bool :=
  if count ≤ index then false
  else if siblings.length ≠ (if count ≤ 1 then 0 else (count - 1).log2 + 1) then false
  else if siblings.any (·.length != 32) then false
  else climb root leaf index count siblings

attribute [irreducible] txOutput merkle

end Clarity.Bitcoin
