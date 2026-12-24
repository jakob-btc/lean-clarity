import Clarity.Check

/-!
# Parser

Turns `.clar` source into the core syntax. Nothing is proven about the parser, so it is part of what
must be trusted or checked. A form or a name that it doesn't know is an error.

It is meant for contracts that the VM has accepted, and doesn't look for every mistake. It does refuse what would run
differently here: names that the VM reserves or finds taken, and what `Clarity.Check` looks for.
-/
namespace Clarity.Parse

inductive Sx where
  | atom (s : String)
  | uint (n : Nat)
  | int (i : Int)
  | str (s : String)
  | ustr (s : String)
  | buff (b : List Nat)
  /-- `'SP….name`, or `.name` with no address. -/
  | principal (addr : Option String) (name : Option String)
  /-- `'SP….name.trait`, or `.name.trait`. -/
  | field (addr : Option String) (name trait : String)
  | list (xs : List Sx)
  | tuple (fs : List (String × Sx))
  /-- What only the order of the definitions depends on (see `refers`): comments, and the second of every two items in a tuple, counting
  names, values and comments. `plain` drops them. -/
  | comment
  | noted (fs : List (String × Sx)) (seconds : List Sx)
deriving Repr, Inhabited

partial def Sx.plain : Sx → Sx
  | .list xs => .list ((xs.filter (· matches .comment |> not)).map plain)
  | .tuple fs | .noted fs _ => .tuple (fs.map fun (n, x) => (n, x.plain))
  | x => x

abbrev M := Except String

/-! ## Reader -/

def nameChar (c : Char) : Bool := c.isAlphanum || "-_!?+<>=/*.".contains c

partial def skip : List Char → List Char
  | ';' :: ';' :: cs => skip (cs.dropWhile (· != '\n'))
  | c :: cs => if c.isWhitespace then skip cs else c :: cs
  | [] => []

/-- The comments that come next, and the rest. -/
partial def comments : List Char → List Sx × List Char
  | ';' :: ';' :: cs => let (xs, cs) := comments (cs.dropWhile (· != '\n')); (.comment :: xs, cs)
  | c :: cs => if c.isWhitespace then comments cs else ([], c :: cs)
  | [] => ([], [])

/-- The second of every two. -/
def seconds : List Sx → List Sx
  | _ :: x :: xs => x :: seconds xs
  | _ => []

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- The character of a `\u{…}` escape, after the brace. -/
def readEscape (cs : List Char) : M (Char × List Char) := do
  let digits := cs.takeWhile (· != '}')
  let some n := digits.foldlM (init := 0) fun n c => (hexDigit c).map (16 * n + ·) | throw "bad string escape"
  if h : n.isValidChar then
    if digits.isEmpty || (cs.drop digits.length).isEmpty then throw "bad string escape"
    return (Char.ofNatAux n h, cs.drop (digits.length + 1))
  else throw "bad string escape"

/-- `wide` is for UTF-8 strings, which also have `\u{…}`. -/
partial def readStr (acc : List Char) (cs : List Char) (wide : Bool := false) : M (String × List Char) :=
  let readStr acc cs := readStr acc cs wide
  match cs with
  | '"' :: cs => .ok (String.ofList acc.reverse, cs)
  | '\\' :: 'n' :: cs => readStr ('\n' :: acc) cs
  | '\\' :: 't' :: cs => readStr ('\t' :: acc) cs
  | '\\' :: 'r' :: cs => readStr ('\r' :: acc) cs
  | '\\' :: '0' :: cs => readStr ('\x00' :: acc) cs
  | '\\' :: '"' :: cs => readStr ('"' :: acc) cs
  | '\\' :: '\\' :: cs => readStr ('\\' :: acc) cs
  | '\\' :: 'u' :: '{' :: cs => do
    unless wide do throw "unsupported string escape"
    let (c, cs) ← readEscape cs
    readStr (c :: acc) cs
  | '\\' :: _ => .error "unsupported string escape"
  | c :: cs => readStr (c :: acc) cs
  | [] => .error "unterminated string"

def hexBytes : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: cs => do return (16 * (← hexDigit a) + (← hexDigit b)) :: (← hexBytes cs)
  | _ => none

def splitPrincipal (t : String) : Sx :=
  match t.splitOn "." with
  | [a] => .principal (some a) none
  | [a, n] => .principal (if a.isEmpty then none else some a) (some n)
  | a :: n :: t :: _ => .field (if a.isEmpty then none else some a) n t
  | [] => .principal none none

def classify (t : String) : M Sx :=
  let cs := t.toList
  match cs with
  | 'u' :: d :: _ =>
    if d.isDigit then
      match (String.ofList cs.tail).toNat? with
      | some n => if n ≤ maxUint then .ok (.uint n) else .error s!"uint out of range: {t}"
      | none => .error s!"bad uint: {t}"
    else .ok (.atom t)
  | '0' :: 'x' :: h => match hexBytes h with
    | some b => .ok (.buff b)
    | none => .error s!"bad buffer: {t}"
  | '.' :: _ => .ok (splitPrincipal t)
  | c :: _ =>
    if c.isDigit || (c == '-' && cs.length > 1) then
      match t.toInt? with
      | some i => if minInt ≤ i ∧ i ≤ maxInt then .ok (.int i) else .error s!"int out of range: {t}"
      | none => .error s!"bad int: {t}"
    else .ok (.atom t)
  | [] => .error "empty token"

mutual
partial def readOne (cs : List Char) : M (Sx × List Char) :=
  match skip cs with
  | '(' :: cs => do let (xs, cs) ← readMany ')' cs; return (.list xs, cs)
  | '{' :: cs => do let (fs, xs, cs) ← readFields cs; return (.noted fs (seconds xs), cs)
  | '"' :: cs => do let (s, cs) ← readStr [] cs; return (.str s, cs)
  | 'u' :: '"' :: cs => do let (s, cs) ← readStr [] cs true; return (.ustr s, cs)
  | '\'' :: cs =>
    let t := cs.takeWhile nameChar
    .ok (splitPrincipal (String.ofList t), cs.drop t.length)
  | c :: cs =>
    if nameChar c then do
      let t := (c :: cs).takeWhile nameChar
      return (← classify (String.ofList t), (c :: cs).drop t.length)
    else .error s!"unexpected character {c}"
  | [] => .error "unexpected end of input"
partial def readMany (close : Char) (cs : List Char) : M (List Sx × List Char) :=
  match comments cs with
  | (before, c :: cs') =>
    if c == close then .ok (before, cs') else do
      let (x, cs) ← readOne (c :: cs')
      let (xs, cs) ← readMany close cs
      return (before ++ x :: xs, cs)
  | (_, []) => .error "unclosed list"
/-- The fields, and all the items with the comments. -/
partial def readFields (cs : List Char) : M (List (String × Sx) × List Sx × List Char) :=
  match comments cs with
  | (before, '}' :: cs) => .ok ([], before, cs)
  | (before, ',' :: cs) => do let (fs, xs, cs) ← readFields cs; return (fs, before ++ xs, cs)
  | (before, cs) => do
    let t := cs.takeWhile nameChar
    if t.isEmpty then throw "expected a tuple field"
    match comments (cs.drop t.length) with
    | (mid, ':' :: cs) =>
      let (late, cs) := comments cs
      let (v, cs) ← readOne cs
      let (fs, xs, cs) ← readFields cs
      return ((String.ofList t, v) :: fs, before ++ .atom (String.ofList t) :: mid ++ late ++ v :: xs, cs)
    | _ => throw s!"expected ':' after {String.ofList t}"
end

/-- Say on which line of a source something is wrong. -/
def atLine {α : Type} (n : Nat) (r : M α) : M α := r.mapError (s!"line {n}: " ++ ·)

/-- The forms of a source with their comments, each with the line it starts on. -/
partial def readLines (cs : List Char) (line : Nat := 1) : M (List (Nat × Sx)) :=
  let after (cs rest : List Char) (line : Nat) := line + (cs.take (cs.length - rest.length)).count '\n'
  match skip cs with
  | [] => .ok []
  | rest => do
    let line := after cs rest line
    let (x, cs) ← atLine line (readOne rest)
    return (line, x) :: (← readLines cs (after rest cs line))

def readAll (cs : List Char) : M (List Sx) := return (← readLines cs).map (·.2.plain)

/-! ## Addresses -/

def c32Digit (c : Char) : Option Nat :=
  let i := ("0123456789ABCDEFGHJKMNPQRSTVWXYZ".toList).idxOf c
  if i < 32 then some i else none

/-- Decode `S<version><hash160 and checksum>`. The checksum is dropped without being checked. -/
def addressCode (a : String) : M Nat :=
  match a.toList with
  | 'S' :: v :: rest => do
    let some v := c32Digit v | throw s!"bad address {a}"
    let n ← rest.foldlM (init := 0) fun n c => match c32Digit c with
      | some d => pure (32 * n + d)
      | none => throw s!"bad address {a}"
    unless n / 2 ^ 32 < 2 ^ 160 do throw s!"bad address {a}"
    return v * 2 ^ 160 + n / 2 ^ 32
  | _ => .error s!"bad address {a}"

def principal (deployer : Nat) (addr name : Option String) : M Principal := do
  let code ← match addr with
    | some a => addressCode a
    | none => pure deployer
  return match name with
    | some n => .contract code n
    | none => .standard code

/-! ## Core syntax -/

structure Env where
  self : Principal
  /-- The Clarity version that the contract was deployed with. -/
  version : Nat := 4
  consts : List (String × Value) := []
  /-- The other constants, whose value depends on the state at deployment. -/
  late : List String := []
  fns : List String := []
  constNames : List String := []
  /-- Tokens with a maximum supply. -/
  caps : List (String × Nat) := []
  locals : List String := []
  /-- The names of traits, and which each one is. -/
  traits : List (String × TraitId) := []
  /-- The types of its data variables, of its maps' keys and values, and of its non-fungible tokens' identifiers. -/
  vars : List (String × Shape) := []
  maps : List (String × Shape × Shape) := []
  nfts : List (String × Shape) := []

def Env.deployer (g : Env) : Nat := principalCode g.self
/-- The data variable that holds a late constant. No source can name it, so nothing else writes it. -/
def lateName (n : String) : String := n ++ "#"
/-- A contract's address says which network it is on: versions 22 and 20 are mainnet's. -/
def Env.mainnet (g : Env) : Bool := g.deployer / 2 ^ 160 ∈ [22, 20]
/-- The versions of the network's addresses: with one signature, and with several. -/
def Env.versions (g : Env) : List Nat := if g.mainnet then [22, 20] else [26, 21]

def eager : List (String × Op) := [
  ("+", .add), ("-", .sub), ("*", .mul), ("/", .div), ("mod", .mod), ("pow", .pow),
  ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge), ("not", .not), ("is-eq", .isEq),
  ("some", .mkSome), ("ok", .mkOk), ("err", .mkErr), ("is-some", .isSome), ("is-none", .isNone),
  ("is-ok", .isOk), ("is-err", .isErr), ("default-to", .defaultTo), ("unwrap-panic", .unwrapPanic),
  ("unwrap-err-panic", .unwrapErrPanic), ("merge", .merge), ("list", .mkList), ("len", .len), ("buff-to-uint-be", .buffToUint),
  ("print", .print), ("contract-hash?", .contractHash), ("stx-account", .stxAccount),
  ("stx-get-balance", .stxBalance), ("stx-transfer?", .stxTransfer), ("stx-transfer-memo?", .stxTransfer), ("stx-burn?", .stxBurn)] ++
  ([("to-int", .toInt), ("to-uint", .toUint), ("xor", .bitXor), ("bit-xor", .bitXor), ("bit-and", .bitAnd), ("bit-or", .bitOr),
    ("bit-not", .bitNot), ("bit-shift-left", .shiftLeft), ("bit-shift-right", .shiftRight), ("sqrti", .sqrti), ("log2", .log2),
    ("int-to-ascii", .intToAscii), ("int-to-utf8", .intToUtf8), ("string-to-int?", .stringToInt), ("string-to-uint?", .stringToUint),
    ("buff-to-uint-le", .buffToUintLe), ("buff-to-int-be", .buffToIntBe), ("buff-to-int-le", .buffToIntLe),
    ("to-consensus-buff?", .toConsensus), ("append", .append), ("concat", .concat), ("as-max-len?", .asMaxLen),
    ("element-at", .elementAt), ("element-at?", .elementAt), ("index-of", .indexOf), ("index-of?", .indexOf), ("slice?", .slice),
    ("replace-at?", .replaceAt), ("sha256", .sha256), ("sha512", .sha512), ("sha512/256", .sha512t256), ("hash160", .hash160),
    ("keccak256", .keccak256), ("to-ascii?", .toAscii), ("secp256k1-decompress?", .k1Decompress),
    ("ed25519-verify", .edVerify), ("verify-merkle-proof", .merkleProof), ("get-bitcoin-tx-output?", .bitcoinOutput)] : List (String × PureOp)).map fun (n, o) => (n, .pure o)

/-- Built-ins whose first argument is a name rather than an expression. -/
def named : List (String × (String → Op)) := [
  ("var-get", .varGet), ("ft-get-balance", .ftBalance), ("ft-get-supply", .ftSupply), ("ft-transfer?", .ftTransfer), ("ft-burn?", .ftBurn),
  ("get", .get)]

/-- Those that work on a data variable, a map or a non-fungible token, whose type they need. -/
def stored : List String := ["var-set", "map-get?", "map-set", "map-insert", "map-delete", "nft-get-owner?", "nft-mint?", "nft-transfer?", "nft-burn?"]

def Env.storage (g : Env) (f n : String) : M Op :=
  let find {α} (l : List (String × α)) (what : String) : M α := match l.lookup n with
    | some t => .ok t
    | none => .error s!"{what} {n} is not defined"
  match f with
  | "var-set" => return .varSet n (← find g.vars "data variable")
  | "map-get?" => return .mapGet n (← find g.maps "map").1
  | "map-set" => do let (k, v) ← find g.maps "map"; return .mapSet n k v
  | "map-insert" => do let (k, v) ← find g.maps "map"; return .mapInsert n k v
  | "map-delete" => return .mapDelete n (← find g.maps "map").1
  | "nft-get-owner?" => return .nftOwner n (← find g.nfts "token")
  | "nft-mint?" => return .nftMint n (← find g.nfts "token")
  | "nft-transfer?" => return .nftTransfer n (← find g.nfts "token")
  | "nft-burn?" => return .nftBurn n (← find g.nfts "token")
  | _ => .error s!"{f} doesn't work on storage"

def keywordExprs : List (String × Expr) := [
  ("true", .lit (.bool true)), ("false", .lit (.bool false)), ("none", .lit .none),
  ("tx-sender", .op .txSender []), ("contract-caller", .op .contractCaller []),
  ("current-contract", .op .currentContract []), ("stacks-block-time", .op .blockTime []),
  ("stacks-block-height", .op .stacksHeight []), ("burn-block-height", .op .burnHeight []),
  -- since Stacks 3.0, older contracts get the tenure's height for `block-height`
  ("tenure-height", .op .tenureHeight []), ("block-height", .op .tenureHeight []),
  ("stx-liquid-supply", .op .stxSupply []), ("tx-sponsor?", .op .sponsor [])]

/-- Names that came with a later version than Clarity 1, or that left. Before and after, a contract can use them for its own. -/
def since : List (String × Nat × Nat) :=
  let from_ (v : Nat) (ns : List String) : List (String × Nat × Nat) := ns.map (·, v, 99)
  [("block-height", 1, 2), ("as-contract", 1, 3), ("get-block-info?", 1, 2), ("at-block", 1, 4), ("with-stacking", 4, 5)] ++
  from_ 2 ["is-in-mainnet", "chain-id", "tx-sponsor?", "element-at?", "index-of?", "buff-to-int-le", "buff-to-uint-le", "buff-to-int-be",
    "buff-to-uint-be", "is-standard", "principal-destruct?", "principal-construct?", "string-to-int?", "string-to-uint?", "int-to-ascii",
    "int-to-utf8", "get-burn-block-info?", "stx-transfer-memo?", "stx-account", "bit-and", "bit-or", "bit-not", "bit-shift-left",
    "bit-shift-right", "bit-xor", "slice?", "to-consensus-buff?", "from-consensus-buff?", "replace-at?"] ++
  from_ 3 ["stacks-block-height", "tenure-height", "get-stacks-block-info?", "get-tenure-info?"] ++
  from_ 4 ["stacks-block-time", "current-contract", "contract-hash?", "to-ascii?", "restrict-assets?", "as-contract?", "with-stx", "with-ft",
    "with-nft", "with-all-assets-unsafe", "secp256r1-verify"] ++
  from_ 6 ["with-staking", "with-pox", "verify-merkle-proof", "get-bitcoin-tx-output?", "ed25519-verify", "secp256k1-decompress?"]

def Env.has (g : Env) (n : String) : Bool := match since.lookup n with
  | some (a, b) => decide (a ≤ g.version ∧ g.version ≤ b)
  | none => true

/-- The keywords of the contract's version. -/
def keywords (g : Env) : List (String × Expr) := keywordExprs.filter (g.has ·.1)

/-- What a contract can ask about its network. -/
def network (g : Env) : List (String × Expr) := List.filter (g.has ·.1) [
  ("is-in-mainnet", .lit (.bool g.mainnet)), ("is-in-regtest", .lit (.bool false)),
  ("chain-id", .lit (.uint (if g.mainnet then 1 else 2 ^ 31)))]

/-- What can be asked about a block, by function, with the version that each of `get-block-info?` came with. -/
def blockInfos : List (String × List (String × BlockInfo × Nat)) := [
  ("get-stacks-block-info?", [("time", .time, 1), ("header-hash", .headerHash, 1), ("id-header-hash", .idHeaderHash, 1)]),
  ("get-tenure-info?", [("time", .tenureTime, 1), ("vrf-seed", .vrfSeed, 1), ("burnchain-header-hash", .burnHash, 1),
    ("miner-address", .miner, 1), ("miner-spend-winner", .spendWinner, 1), ("miner-spend-total", .spendTotal, 1), ("block-reward", .reward, 1)]),
  ("get-block-info?", [("time", .tenureTime, 1), ("header-hash", .headerHash, 1), ("id-header-hash", .idHeaderHash, 1), ("vrf-seed", .vrfSeed, 1),
    ("burnchain-header-hash", .burnHash, 1), ("miner-address", .miner, 1), ("miner-spend-winner", .spendWinner, 2),
    ("miner-spend-total", .spendTotal, 2), ("block-reward", .reward, 2)])]

/-- Forms that `form` reads one by one. -/
def forms : List String := ["ft-mint?", "if", "begin", "let", "and", "or", "asserts!", "try!", "unwrap!", "unwrap-err!", "match", "contract-of",
  "tuple", "fold", "map", "filter", "contract-call?", "as-contract", "as-contract?", "restrict-assets?", "with-ft", "with-nft", "with-stx",
  "with-stacking", "with-staking", "with-pox", "with-all-assets-unsafe", "secp256k1-recover?", "secp256k1-verify", "secp256r1-verify", "at-block",
  "get-block-info?", "get-burn-block-info?", "get-stacks-block-info?", "get-tenure-info?", "is-standard", "principal-of?", "principal-construct?",
  "principal-destruct?", "from-consensus-buff?"]

def isNative (n : String) : Bool :=
  (eager.lookup n).isSome || (named.lookup n).isSome || stored.contains n || forms.contains n

/-- Names that the language has in the contract's version. From Clarity 3 on, `block-height` is reserved though it's gone. -/
def Env.reserved (g : Env) (n : String) : Bool :=
  g.has n && (isNative n || ((keywordExprs ++ network g).lookup n).isSome) ||
  n == "block-height" && 3 ≤ g.version

/-- Bring a name into scope. The VM never lets one hide another. -/
def Env.bind (g : Env) (n : String) : M Env := do
  if g.reserved n then throw s!"{n}: the name is reserved"
  if g.locals.contains n || g.fns.contains n || g.constNames.contains n then throw s!"{n}: the name is taken"
  return { g with locals := n :: g.locals }

def arity : List (String × Nat) := [("var-get", 0), ("var-set", 1), ("map-get?", 1), ("map-set", 2), ("map-insert", 2), ("map-delete", 1),
  ("ft-get-balance", 1), ("ft-get-supply", 0), ("ft-transfer?", 3), ("ft-burn?", 2), ("nft-get-owner?", 1), ("nft-mint?", 2),
  ("nft-transfer?", 3), ("nft-burn?", 2), ("get", 1)]

/-- The VM aborts at an allowance for a token whose name couldn't be one. -/
def checkToken (t : String) : M Unit := do
  unless isTokenName t do throw s!"{t.quote} can't be a token's name, and the VM aborts here"

/-! ### Built-ins given to `map`, `fold` and `filter`

`(fold + amounts u0)` becomes a fold with a private function `+#2`, which the contract gets as if it had defined it. It can't
clash with one from the source, where names have no `#`. -/

/-- The built-ins given to `map`, `fold` and `filter`, with their number of arguments. -/
partial def passed (fns : List String) : Sx → List (String × Nat)
  -- a field or a local name is not a function
  | .list (.atom "tuple" :: fs) => fs.flatMap fun | .list [_, e] => passed fns e | _ => []
  | .list (.atom "let" :: .list bs :: es) =>
    bs.flatMap (fun | .list [_, e] => passed fns e | _ => []) ++ es.flatMap (passed fns)
  | .list xs => (match xs with
    | .atom f :: .atom h :: es =>
      if fns.contains h then [] else
      if f = "fold" then [(h, 2)] else if f = "filter" then [(h, 1)] else if f = "map" && !es.isEmpty then [(h, es.length)] else []
    | _ => []) ++ xs.flatMap (passed fns)
  | .tuple fs => fs.flatMap fun f => passed fns f.2
  | _ => []

def nativeName (f : String) (n : Nat) : String := s!"{f}#{n}"
def nativeParams (n : Nat) : List String := (List.range n).map toString

/-- The function that `map`, `fold` or `filter` calls for each item, with `n` arguments. -/
def callee (g : Env) (f : String) (n : Nat) : String := if g.fns.contains f then f else nativeName f n

/-- A type with its lengths. -/
partial def shape (g : Env) : Sx → M Shape
  | .atom "uint" => .ok .uint | .atom "int" => .ok .int | .atom "bool" => .ok .bool | .atom "principal" => .ok .principal
  | .list [.atom "buff", .int n] => .ok (.buff n.toNat)
  | .list [.atom "string-ascii", .int n] => .ok (.ascii n.toNat)
  | .list [.atom "string-utf8", .int n] => .ok (.utf8 n.toNat)
  | .list [.atom "optional", t] => return .opt (← shape g t)
  | .list [.atom "response", a, b] => return .resp (← shape g a) (← shape g b)
  | .list [.atom "list", .int n, t] => return .list n.toNat (← shape g t)
  | .list (.atom "tuple" :: fs) => do shape g (.tuple (← fs.mapM fun | .list [.atom n, t] => .ok (n, t) | _ => .error "bad type"))
  | .tuple fs => do
    let fs ← fs.mapM fun (n, t) => return (n, ← shape g t)
    return (fs.mergeSort fun a b => !decide (b.1 < a.1)).foldr (fun (n, t) rest => .field n t rest) .nil
  | .atom n => match g.traits.lookup ((n.drop 1).dropEnd 1).toString with
    | some t => .ok (.trait t)
    | none => .error s!"bad type {n}"
  | _ => .error "bad type"

/-- What stands for a trait until `Contract.withTraits` puts in which one it is. -/
def noTrait : TraitId := (.standard 0, "")

mutual
partial def expr (g : Env) : Sx → M Expr
  | .uint n => .ok (.lit (.uint n))
  | .int i => .ok (.lit (.int i))
  | .str s => .ok (.lit (.ascii s))
  | .ustr s => .ok (.lit (.utf8 s))
  | .buff b => .ok (.lit (.buff b))
  | .principal a n => do return .lit (.principal (← principal g.deployer a n))
  | .tuple fs => do return .tuple (fs.map (·.1)) (← fs.mapM fun f => expr g f.2)
  | .field _ n t => .error s!"trait {n}.{t} used as a value"
  | .atom n =>
    if g.locals.contains n then .ok (.var n) else
    match (keywords g ++ network g).lookup n, g.consts.lookup n with
    | some e, _ => .ok e
    | _, some v => .ok (.lit v)
    | _, _ => if g.late.contains n then return .op (.varGet (lateName n)) [] else throw s!"unknown name {n}"
  | .list (.atom f :: args) => form g f args
  | .list _ => .error "expected a function name"
  | .comment | .noted .. => .error "comments are dropped before this"

partial def body (g : Env) : List Sx → M Expr
  | [] => .error "empty body"
  | [e] => expr g e
  | e :: es => do return .seq (← expr g e) (← body g es)

partial def form (g : Env) (f : String) (args : List Sx) : M Expr := do
  if g.fns.contains f then return .call f (← args.mapM (expr g))
  unless g.has f do throw s!"{f} is not in Clarity {g.version}"
  if let some o := eager.lookup f then return .op o (← args.mapM (expr g))
  if f == "ft-mint?" then
    let .atom n :: rest := args | throw "ft-mint?: expected a name"
    return .op (.ftMint n (g.caps.lookup n)) (← rest.mapM (expr g))
  if (named.lookup f).isSome || stored.contains f then
    match args with
    | .atom n :: rest =>
      -- before epoch 4.1 the type checker let extra arguments of some of these through; the VM aborts
      if let some k := arity.lookup f then unless rest.length = k do throw s!"{f}: expected {k + 1} arguments"
      let o ← match named.lookup f with | some o => pure (o n) | none => g.storage f n
      return .op o (← rest.mapM (expr g))
    | _ => throw s!"{f}: expected a name"
  match f, args with
  | "if", [c, t, e] => return .ite (← expr g c) (← expr g t) (← expr g e)
  | "begin", es => body g es
  -- the names of one `let` are bound in turn, so this goes over them one by one
  | "let", .list bs :: es =>
    match bs with
    | [] => body g es
    -- the VM accepts a reserved name here, and aborts when it gets to it
    | .list [.atom n, e] :: rest => if g.reserved n then return refused else return .let1 n (← expr g e) (← form (← g.bind n) "let" (.list rest :: es))
    | _ => throw "let: bad binding"
  | "and", [e] => expr g e
  | "and", e :: es => return .ite (← expr g e) (← form g "and" es) (.lit (.bool false))
  | "or", [e] => expr g e
  | "or", e :: es => return .ite (← expr g e) (.lit (.bool true)) (← form g "or" es)
  | "asserts!", [c, t] => return .ite (← expr g c) (.lit (.bool true)) (.ret (← expr g t))
  | "try!", [e] => return .tryE (← expr g e)
  | "unwrap!", [e, t] => return .unwrapE (← expr g e) (← expr g t)
  | "unwrap-err!", [e, t] => return .unwrapErrE (← expr g e) (← expr g t)
  | "match", [e, .atom n, a, b] => return .matchOpt (← expr g e) n (← branch n a) (← expr g b)
  | "match", [e, .atom n, a, .atom m, b] =>
    return .matchRes (← expr g e) n (← branch n a) m (← branch m b)
  -- the same value here, but not to `Clarity.Check`, which knows it by this name
  | "contract-of", [.atom n] => return .let1 "contract-of#" (← expr g (.atom n)) (.var "contract-of#")
  | "tuple", fs => do
    let fs ← fs.mapM fun | .list [.atom n, e] => .ok (n, e) | _ => .error "tuple: bad field"
    expr g (.tuple fs)
  | "fold", [.atom h, l, i] => return .fold (callee g h 2) (← expr g l) (← expr g i)
  | "map", .atom h :: ls => return .map (callee g h ls.length) (← ls.mapM (expr g))
  | "filter", [.atom h, l] => return .filter (callee g h 1) (← expr g l)
  | "contract-call?", .principal a n :: .atom h :: es =>
    return .callContract (← principal g.deployer a n) h (← es.mapM (expr g))
  | "contract-call?", .atom t :: .atom h :: es =>
    if g.locals.contains t then return .callTrait t noTrait h (← es.mapM (expr g))
    if let some (.principal p) := g.consts.lookup t then return .callContract p h (← es.mapM (expr g))
    throw s!"contract-call?: {t} is not a trait parameter"
  | "as-contract", es => return .asSelf (← body g es)
  | "as-contract?", .list as :: es =>
    let as ← as.mapM (allowance g)
    return .asContract (as.map (·.1)) (as.flatMap (·.2)) (← body g es)
  | "restrict-assets?", o :: .list as :: es =>
    let as ← as.mapM (allowance g)
    if as.any (·.1 == .all) then throw "restrict-assets?: with-all-assets-unsafe is not allowed here"
    return .restrict (← expr g o) (as.map (·.1)) (as.flatMap (·.2)) (← body g es)
  | "secp256k1-recover?", [m, sig] =>
    return .let1 "message#" (.op (.pure (.sized 32)) [← expr g m]) (.op (.pure .k1Recover) [.var "message#", ← expr g sig])
  | "secp256k1-verify", [m, sig, k] => signature m sig k 33 true .k1Verify
  | "secp256r1-verify", [m, sig, k] => signature m sig k 33 false (.r1Verify (decide (g.version ≤ 4)))
  | "at-block", [_, _] => return refused
  | "get-burn-block-info?", [.atom "header-hash", h] => return .op .burnHeader [← expr g h]
  | "get-burn-block-info?", [.atom "pox-addrs", h] => return .op .burnPox [← expr g h]
  | "principal-of?", [k] =>
    return .op (.pure (.principalOf (if g.version = 1 then 26 else g.versions.headD 22))) [← expr g k]
  | "is-standard", [p] => return .op (.pure (.isStandard g.versions)) [← expr g p]
  | "principal-destruct?", [p] => return .op (.pure (.destruct g.versions)) [← expr g p]
  | "principal-construct?", v :: h :: name =>
    unless name.length ≤ 1 do throw "principal-construct?: too many arguments"
    return .op (.pure (.construct g.versions)) (← (v :: h :: name).mapM (expr g))
  | "from-consensus-buff?", [t, b] => return .op (.pure (.fromConsensus (← shape g t))) [← expr g b]
  | _, _ =>
    if let some ps := blockInfos.lookup f then
      if let [.atom p, h] := args then
        if let some (i, v) := ps.lookup p then
          -- since Stacks 3.0, older contracts count blocks by tenure on mainnet
          if v ≤ g.version then return .op (.blockInfo i (f == "get-block-info?" && g.mainnet)) [← expr g h]
        throw s!"{f}: unknown property {p}"
    throw s!"cannot parse ({f} …)"
where
  refused : Expr := .op (.pure .refused) []
  /-- A branch of `match` that binds `n`. The VM looks at the name only when it takes the branch. -/
  branch (n : String) (e : Sx) : M Expr := do if g.reserved n then return refused else expr (← g.bind n) e
  /-- The VM looks at the message, then at the signature, and evaluates the key only if the signature is well-formed. -/
  signature (m sig k : Sx) (keySize : Nat) (k1 : Bool) (o : PureOp) : M Expr := do
    return .let1 "message#" (.op (.pure (.sized 32)) [← expr g m]) (.let1 "signature#" (← expr g sig)
      (.ite (.op (.pure (.signed k1)) [.var "signature#"])
        (.op (.pure o) [.var "message#", .var "signature#", .op (.pure (.sized keySize)) [← expr g k]]) (.lit (.bool false))))

partial def allowance (g : Env) : Sx → M (Allow × List Expr)
  | .list [.atom "with-ft", c, t, a] => token .ft .ftNamed c t a
  | .list [.atom "with-nft", c, t, ids] => token .nft .nftNamed c t ids
  | .list [.atom "with-stx", a] => do return (.stx, [← expr g a])
  | .list [.atom "with-stacking", a] | .list [.atom "with-staking", a] => do return (.stacking, [← expr g a])
  | .list [.atom "with-pox"] => .ok (.pox, [])
  | .list [.atom "with-all-assets-unsafe"] => .ok (.all, [])
  | _ => .error "unknown allowance"
where
  token (known : String → Allow) (named : Allow) (c t rest : Sx) : M (Allow × List Expr) := do
    match ← expr g t with
    | .lit (.ascii t) => checkToken t; return (known t, [← owner c, ← expr g rest])
    | e => return (named, [← owner c, .op (.pure .tokenName) [e], ← expr g rest])
  owner (c : Sx) : M Expr := do
    match ← expr g c with
    | e@(.lit (.principal (.contract _ _))) | e@(.op .currentContract _) => return e
    | e => return .op (.pure .aContract) [e]
end

/-- The private functions for the built-ins given to `map`, `fold` and `filter`. -/
def natives (g : Env) (xs : List Sx) : M (List (String × FnDef)) :=
  (xs.flatMap (passed g.fns)).eraseDups.mapM fun (f, n) => do
    let ps := nativeParams n
    return (nativeName f n, ⟨.priv, ps, ← form { g with locals := ps } f (ps.map .atom)⟩)

/-! ## Contracts -/

def emptyState : State where
  var _ _ := none
  map _ _ _ := none
  ft _ _ _ := 0
  supply _ _ := 0
  moved := []
  events := []
  time := 0
  height := 0
  burnHeight := 0

partial def Sx.mentions (names : List String) : Sx → Bool
  | .atom s => names.contains s
  | .list xs => xs.any (·.mentions names)
  | .tuple fs => fs.any (·.2.mentions names)
  | _ => false

/-- Evaluate an expression that uses no state: a constant or a test argument. One that depends on the
block would get a wrong value here, and one that writes would lose the write, so both are refused. `tx-sender` is
fine: it is the account that deploys the contract, whose address the contract has. -/
def closed (g : Env) (x : Sx) : M Value := do
  if x.mentions ["stacks-block-time", "stacks-block-height", "burn-block-height", "tenure-height", "block-height",
      "ft-get-balance", "ft-get-supply", "ft-mint?", "ft-burn?", "ft-transfer?", "nft-get-owner?", "nft-mint?",
      "nft-transfer?", "nft-burn?", "stx-get-balance", "stx-transfer?", "stx-transfer-memo?", "stx-burn?", "map-get?", "map-set",
      "map-insert", "map-delete", "var-get", "var-set", "print", "stx-liquid-supply", "tx-sponsor?", "stx-account", "contract-hash?",
      "get-block-info?", "get-stacks-block-info?", "get-tenure-info?", "get-burn-block-info?"] then throw "constant depends on or changes the state"
  let deployer := .standard g.deployer
  let c : Contract := { id := g.self, fns := ← natives g [x], init := [] }
  let e ← expr g x
  discard (Check.expr [c] c [] e |>.run {})
  Check.onDeploy [c] c e
  match eval ⟨callN [c] 1, World.fit [c]⟩ ⟨deployer, deployer, g.self⟩ [] e emptyState with
  | .ok v _ => return v
  | _ => throw "not a constant expression"

def params (g : Env) : List Sx → M (Env × List (String × Shape))
  | [] => .ok (g, [])
  | .list [.atom n, t] :: rest => do
    let (g, ps) ← params (← g.bind n) rest
    return (g, (n, ← shape g t) :: ps)
  | _ => .error "bad parameter"

def fnKind : String → Option FnKind
  | "define-private" => some .priv
  | "define-public" => some .pub
  | "define-read-only" => some .readOnly
  | _ => none

/-- The source as read, in the plain form that `harness/ast.mjs` gives the official parser's result. -/
partial def Sx.show (deployer : Nat) : Sx → M String
  | .atom s => .ok s
  | .uint n => .ok s!"u{n}"
  | .int i => .ok (toString i)
  | .str s => .ok (chars "a" (s.toList.map Char.toNat))
  | .ustr s => .ok (chars "u" (s.toList.map Char.toNat))
  | .buff b => .ok (chars "0x" b)
  | .principal a n => do return showPrincipal (← Parse.principal deployer a n)
  | .field a n t => do return s!"{showPrincipal (← Parse.principal deployer a (some n))}.{t}"
  | .list xs => do return s!"({" ".intercalate (← xs.mapM (Sx.show deployer))})"
  | .tuple fs => do
    let fs ← fs.mapM fun (n, x) => do return s!"({n} {← x.show deployer})"
    return s!"({" ".intercalate ("tuple" :: fs)})"
  | .comment | .noted .. => .error "comments are dropped before this"
where
  chars (tag : String) (cs : List Nat) := s!"{tag}[{" ".intercalate (cs.map toString)}]"
  showPrincipal : Principal → String
    | .standard c => s!"'{c}"
    | .contract c n => s!"'{c}.{n}"

/-- Contracts may use a function before defining it, so names are collected first. -/
def fnNames (xs : List Sx) : List String := xs.filterMap fun
  | .list (.atom k :: .list (.atom n :: _) :: _) => if (fnKind k).isSome then some n else none
  | _ => none

/-- The values of the constants. One may use another that is defined further down, so this goes over those that are left
until none is, or none of them can be read. Those are set when the contract is deployed. -/
def constants (g : Env) : (passes : Nat) → (left : List (String × Sx)) → Env
  | _, [] => g
  | 0, left => { g with late := left.map (·.1) }
  | passes + 1, left =>
    let (g, rest) := left.foldl (init := (g, [])) fun (g, rest) (n, e) => match closed g e with
      | .ok v => ({ g with consts := (n, v) :: g.consts }, rest)
      | .error _ => (g, rest ++ [(n, e)])
    constants g passes rest

/-! ### Order

The VM first sorts what a contract defines, so that each definition comes after those it refers to. A data variable's initial
value and a call at the top level run in that order. -/

/-- What starts a definition. A function may have another name that starts with `define-`. -/
def definers : List String := ["define-constant", "define-data-var", "define-map", "define-public", "define-private", "define-read-only",
  "define-fungible-token", "define-non-fungible-token", "define-trait", "use-trait", "impl-trait"]

/-- The name that a form defines. -/
def defined : Sx → Option String
  | .list (.atom k :: .list (.atom n :: _) :: _) | .list (.atom k :: .atom n :: _) => if definers.contains k && k != "impl-trait" then some n else none
  | _ => none

/-- What a form refers to, in the order that the VM looks. Up to epoch 4.0 it leaves out the target of a `contract-call?`, as here.
Since then it counts. That target can only be a constant, which nothing that runs has to wait for, so what runs is in the same
order either way. In a tuple, a pair or a trait's function, comments count as items: one there can hide what follows it. -/
partial def refers : Sx → List String
  | .atom n => [if n.startsWith "<" && n.endsWith ">" && 2 < n.length then ((n.drop 1).dropEnd 1).toString else n]
  | .noted _ xs => xs.flatMap refers
  | .list xs => list (xs.filter (· matches .comment |> not))
  | _ => []
where
  list : List Sx → List String
    | .atom f :: args => match f, args with
      | "define-constant", _ :: es | "define-data-var", _ :: es => es.flatMap refers
      | "define-public", [sig, b] | "define-private", [sig, b] | "define-read-only", [sig, b] =>
        (match sig with | .list (_ :: ps) => pairs ps | _ => []) ++ refers b
      | "define-map", [_, k, v] => refers k ++ refers v
      | "define-trait", [_, .list fs] => fs.flatMap fun
        | .list [_, a, b] => refers a ++ refers b
        | _ => []
      | "define-fungible-token", [_, e] => refers e
      | "contract-call?", _ :: _ :: es => es.flatMap refers
      | "let", .list bs :: es => if es.isEmpty then [] else pairs bs ++ es.flatMap refers
      | "get", [_, e] => refers e
      | "tuple", fs => pairs fs
      | _, _ => if definers.contains f || f == "get" then [] else refers (.atom f) ++ args.flatMap refers
    | xs => xs.flatMap refers
  pairs (ps : List Sx) : List String := ps.flatMap fun
    | .list [_, e] => refers e
    | _ => []

/-- The positions of the forms, read with their comments, in the VM's order: depth first, each after what it refers to. -/
partial def order (xs : List Sx) : List Nat := Id.run do
  let names := (xs.zipIdx.filterMap fun (x, i) => (defined x).map (·, i)).reverse
  let edges := (xs.map fun x => (refers x).filterMap (List.lookup · names)).toArray
  let mut done := []
  let mut seen := []
  for i in [0:edges.size] do (seen, done) := visit edges i seen done
  return done.reverse
where visit (edges : Array (List Nat)) (i : Nat) (seen done : List Nat) : List Nat × List Nat :=
  if seen.contains i then (seen, done) else
  let (seen, done) := (edges[i]!).foldl (init := (i :: seen, done)) fun (seen, done) j => visit edges j seen done
  (seen, i :: done)

def topLevel (g : Env) (c : Contract) : List Sx → M Contract
  | [] => .ok c
  | .list [.atom "define-constant", .atom n, e] :: xs => do
    if g.late.contains n then
      let e ← (expr g e).mapError (s!"{n}: " ++ ·)
      topLevel g { c with init := c.init ++ [(some (lateName n), e)] } xs
    else topLevel g c xs
  | .list [.atom "define-data-var", .atom n, t, e] :: xs => do
    topLevel g { c with
      init := c.init ++ [(some n, ← expr g e)], decls := { c.decls with vars := c.decls.vars ++ [(n, ← shape g t)] } } xs
  | .list [.atom "define-map", .atom n, k, v] :: xs => do
    topLevel g { c with decls := { c.decls with maps := c.decls.maps ++ [(n, ← shape g k, ← shape g v)] } } xs
  | .list [.atom "define-non-fungible-token", .atom n, t] :: xs => do
    topLevel g { c with decls := { c.decls with nfts := c.decls.nfts ++ [(n, ← shape g t)] } } xs
  | .list [.atom "define-trait", .atom n, .list fs] :: xs => do
    let fs ← fs.mapM fun
      | .list [.atom f, .list ps, r] => return (f, ← ps.mapM (shape g), ← shape g r)
      | _ => throw s!"{n}: bad trait"
    topLevel g { c with decls := { c.decls with traits := c.decls.traits ++ [(n, fs)] } } xs
  | .list [.atom "use-trait", .atom _, .field ..] :: xs => topLevel g c xs
  | .list [.atom "impl-trait", .field a p t] :: xs => do
    topLevel g { c with decls := { c.decls with impls := c.decls.impls ++ [(← principal g.deployer a (some p), t)] } } xs
  | .list (.atom k :: rest) :: xs =>
    match fnKind k, rest with
    | some kind, .list (.atom n :: ps) :: es => do
      let (g', ps) ← (params g ps).mapError (s!"{n}: " ++ ·)
      let b ← (body g' es).mapError (s!"{n}: " ++ ·)
      topLevel g { c with
        fns := c.fns ++ [(n, ⟨kind, ps.map (·.1), b⟩)]
        decls := { c.decls with params := c.decls.params ++ [(n, ps.map (·.2))] } } xs
    | _, _ =>
      match k, rest with
      | "define-fungible-token", [.atom _] | "define-fungible-token", [.atom _, _] => topLevel g c xs
      | _, _ => do
        if definers.contains k then throw s!"top level: cannot parse ({k} …)"
        topLevel g { c with init := c.init ++ [(none, ← expr g (.list (.atom k :: rest)))] } xs
  | x :: xs => do topLevel g { c with init := c.init ++ [(none, ← expr g x)] } xs

/-- Read a contract that was deployed as this version of Clarity. Its check in full needs the contracts it calls:
`Contract.check`, which `clarity_world` does. -/
def contract (id : Principal) (version : Nat) (src : String) : M Contract := do
  unless 1 ≤ version ∧ version ≤ 7 do throw s!"Clarity {version} isn't modelled; 1 to 7 are"
  let read ← readLines src.toList
  let forms := read.map fun (line, x) => (line, x.plain)
  let xs := forms.map (·.2)
  let names := xs.filterMap defined
  for n in names do
    if 1 < names.count n then throw s!"{n} is defined twice"
    if { self := id, version : Env }.reserved n then throw s!"{n}: the name is reserved"
  let consts := xs.filterMap fun
    | .list [.atom "define-constant", .atom n, e] => some (n, e)
    | _ => none
  let traits ← xs.filterMapM fun
    | .list [.atom "define-trait", .atom n, _] => return some (n, id, n)
    | .list [.atom "use-trait", .atom n, .field a p t] => return some (n, ← principal (principalCode id) a (some p), t)
    | _ => return none
  let g := constants { self := id, version, traits, fns := fnNames xs, constNames := consts.map (·.1) } consts.length consts
  let caps ← forms.filterMapM fun
    | (line, .list [.atom "define-fungible-token", .atom n, e]) => atLine line do
      if (refers e).any g.late.contains then throw s!"{n}: a maximum supply that depends on the state isn't modelled"
      match ← closed g e with
      | .uint cap => return some (n, cap)
      | _ => throw s!"{n}: bad maximum supply"
    | _ => return none
  let g ← forms.foldlM (init := { g with caps }) fun g (line, x) => atLine line do match x with
    | .list [.atom "define-data-var", .atom n, t, _] => return { g with vars := (n, ← shape g t) :: g.vars }
    | .list [.atom "define-map", .atom n, k, v] => return { g with maps := (n, ← shape g k, ← shape g v) :: g.maps }
    | .list [.atom "define-non-fungible-token", .atom n, t] => return { g with nfts := (n, ← shape g t) :: g.nfts }
    | _ => return g
  let c ← forms.foldlM (init := ({ id, fns := [], init := [] } : Contract)) fun c (line, x) => atLine line (topLevel g c [x])
  let sorted ← topLevel g { id, fns := [], init := [] } ((order (read.map (·.2))).filterMap (xs[·]?))
  let c := { c with fns := c.fns ++ (← natives g xs), init := sorted.init }
  -- a problem in a function starts with its name
  (c.found [c] >>= c.withTraits).mapError fun (e : String) =>
    match forms.find? fun (_, x) => (defined x).any fun n => e.startsWith s!"{n}: " with
    | some (line, _) => s!"line {line}: {e}"
    | none => e

/-- Parse `SP….name`. -/
def contractId (s : String) : M Principal :=
  match splitPrincipal s with
  | .principal (some a) n => principal 0 (some a) n
  | _ => .error s!"bad contract name {s}"

/-- Read one value written in Clarity, as printed by the VM. -/
def value (s : String) : M Value := do
  let (x, rest) ← readOne s.toList
  let x := x.plain
  unless (skip rest).isEmpty do throw s!"trailing input after value: {s}"
  closed { self := .standard 0 } x

end Clarity.Parse
