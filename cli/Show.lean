import Clarity.Payments

/-!
# What `clarity explore` prints

Terms are written as Clarity. A value that the source names, with `let` or as the result of a read-only or private function, goes by that
name, and is given once below the outcomes.
-/
open Clarity Explore

namespace Show

structure Names where
  short : Principal → String
  self : Principal
  /-- Terms with a name of their own. -/
  given : List (T × String) := []
  /-- Write every number out, as a source needs it. -/
  exact : Bool := false
  /-- Write every item of a list out. -/
  full : Bool := false

def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)
def paren (l : List String) : String := s!"({" ".intercalate l})"

/-- A built-in given to a loop has a number after its name. -/
def plain (f : String) : String := (f.splitOn "#").headD f

def principal (y : Names) (p : Principal) : String := if p = y.self then "current-contract" else
  let s := y.short p
  if s = p.text then s!"'{s}" else s!".{s}"

partial def value (y : Names) : Value → String
  | .uint n => if n = maxUint && !y.exact then "max-uint" else s!"u{n}"
  | .int i => if y.exact then toString i else if i = maxInt then "max-int" else if i = minInt then "min-int" else toString i
  | .bool b => toString b
  | .principal p => principal y p
  | .buff bs => "0x" ++ String.ofList (bs.flatMap fun b => [Nat.digitChar (b / 16), Nat.digitChar (b % 16)])
  | .ascii s => s.quote
  | .utf8 s => s!"u{s.quote}"
  | .none => "none"
  | .some v => paren ["some", value y v]
  | .ok v => paren ["ok", value y v]
  | .err v => paren ["err", value y v]
  | .tuple fs => s!"\{{", ".intercalate (fs.map fun (n, v) => s!"{n}: {value y v}")}}"
  | .list vs => paren ("list" :: ((if y.full then vs else vs.take 12).map (value y) ++ if !y.full && 12 < vs.length then [s!"… {vs.length} items"] else []))

def pure : PureOp → String
  | .toInt => "to-int" | .toUint => "to-uint" | .bitAnd => "bit-and" | .bitOr => "bit-or" | .bitXor => "bit-xor" | .bitNot => "bit-not"
  | .shiftLeft => "bit-shift-left" | .shiftRight => "bit-shift-right" | .sqrti => "sqrti" | .log2 => "log2"
  | .intToAscii => "int-to-ascii" | .intToUtf8 => "int-to-utf8" | .stringToInt => "string-to-int?" | .stringToUint => "string-to-uint?"
  | .buffToUintLe => "buff-to-uint-le" | .buffToIntBe => "buff-to-int-be" | .buffToIntLe => "buff-to-int-le" | .toConsensus => "to-consensus-buff?"
  | .append => "append" | .concat => "concat" | .asMaxLen => "as-max-len?" | .elementAt => "element-at?" | .indexOf => "index-of?"
  | .slice => "slice?" | .replaceAt => "replace-at?" | .sha256 => "sha256" | .sha512 => "sha512" | .sha512t256 => "sha512/256"
  | .hash160 => "hash160" | .keccak256 => "keccak256" | .toAscii => "to-ascii?" | .fromConsensus _ => "from-consensus-buff?"
  | .k1Recover => "secp256k1-recover?" | .k1Verify => "secp256k1-verify" | .k1Decompress => "secp256k1-decompress?" | .edVerify => "ed25519-verify"
  | .r1Verify _ => "secp256r1-verify" | .sized n => s!"has-{n}-bytes" | .signed _ => "well-formed-signature" | .aContract => "is-a-contract" | .tokenName => "is-a-token-name"
  | .merkleProof => "verify-merkle-proof" | .bitcoinOutput => "get-bitcoin-tx-output?" | .isStandard _ => "is-standard" | .principalOf _ => "principal-of?"
  | .destruct _ => "principal-destruct?" | .construct _ => "principal-construct?" | .refused => "refused"

/-- A built-in, and the name that comes before its other arguments. -/
def op (y : Names) (p : Principal) (o : Op) : List String :=
  let here (n : String) := if p = y.self || p = .standard 0 then n else s!"{y.short p}.{n}"
  match o with
  | .pure p => [pure p]
  | .add => ["+"] | .sub => ["-"] | .mul => ["*"] | .div => ["/"] | .mod => ["mod"] | .pow => ["pow"]
  | .lt => ["<"] | .le => ["<="] | .gt => [">"] | .ge => [">="] | .not => ["not"] | .isEq => ["is-eq"]
  | .mkSome => ["some"] | .mkOk => ["ok"] | .mkErr => ["err"] | .isSome => ["is-some"] | .isNone => ["is-none"] | .isOk => ["is-ok"] | .isErr => ["is-err"]
  | .defaultTo => ["default-to"] | .unwrapPanic => ["unwrap-panic"] | .unwrapErrPanic => ["unwrap-err-panic"]
  | .get f => ["get", f] | .merge => ["merge"] | .mkList => ["list"] | .len => ["len"] | .buffToUint => ["buff-to-uint-be"]
  | .varGet n => if n.endsWith "#" then [here (n.dropEnd 1).toString] else ["var-get", here n]
  | .varSet n _ => ["var-set", here n]
  | .mapGet n _ => ["map-get?", here n] | .mapSet n .. => ["map-set", here n] | .mapInsert n .. => ["map-insert", here n] | .mapDelete n _ => ["map-delete", here n]
  | .ftBalance t => ["ft-get-balance", here t] | .ftSupply t => ["ft-get-supply", here t]
  | .ftTransfer t => ["ft-transfer?", here t] | .ftMint t _ => ["ft-mint?", here t] | .ftBurn t => ["ft-burn?", here t]
  | .nftOwner t _ => ["nft-get-owner?", here t] | .nftMint t _ => ["nft-mint?", here t] | .nftTransfer t _ => ["nft-transfer?", here t] | .nftBurn t _ => ["nft-burn?", here t]
  | .stxBalance => ["stx-get-balance"] | .stxTransfer => ["stx-transfer?"] | .stxBurn => ["stx-burn?"]
  | .txSender => ["tx-sender"] | .contractCaller => ["contract-caller"] | .currentContract => ["current-contract"]
  | .blockTime => ["stacks-block-time"] | .stacksHeight => ["stacks-block-height"] | .burnHeight => ["burn-block-height"] | .tenureHeight => ["tenure-height"]
  | .blockInfo i _ => ["get-block-info?", ((reprStr i).splitOn ".").getLastD ""]
  | .burnHeader => ["get-burn-block-info?", "header-hash"] | .burnPox => ["get-burn-block-info?", "pox-addrs"]
  | .contractHash => ["contract-hash?"] | .stxAccount => ["stx-account"] | .stxSupply => ["stx-liquid-supply"] | .sponsor => ["tx-sponsor?"]
  | .print => ["print"]

/-- Those that Clarity writes without parentheses. -/
def bare : Op → Bool
  | .txSender | .contractCaller | .currentContract | .blockTime | .stacksHeight | .burnHeight | .tenureHeight | .stxSupply | .sponsor => true
  | .varGet n => n.endsWith "#"
  | _ => false

mutual
/-- `top` writes the term out even if it has a name. -/
partial def term (y : Names) (t : T) (top : Bool := false) : String :=
  if let (false, some (_, n)) := (top, y.given.find? (·.1 == t)) then n else
  let as (_ : Unit) := t.args.map (term y ·)
  match t.head, t.args with
  | .lit v, _ => value y v
  | .input n, _ => n
  | .read p o n, _ =>
    let s := if bare o then " ".intercalate (op y p o) else paren (op y p o ++ as ())
    if n = 0 then s else s!"(after#{n} {s})"
  | .sum _ f _ n, _ => if n = 0 then paren [f] else s!"(after#{n} {paren [f]})"
  | .op .not, [a] => fact y a false
  | .op .lt, _ | .op .le, _ | .op .isEq, _ | .op .isSome, _ | .op .isOk, _ => fact y t true
  | .op o, _ => if bare o then " ".intercalate (op y (.standard 0) o) else paren (op y (.standard 0) o ++ as ())
  | .tuple ns, _ => s!"\{{", ".intercalate ((ns.zip (as ())).map fun (n, s) => s!"{n}: {s}")}}"
  | .inner, _ => paren ("unwrap-panic" :: as ())
  | .innerErr, _ => paren ("unwrap-err-panic" :: as ())
  | .ite, _ => paren ("if" :: as ())
  | .and, _ => paren ("and" :: as ())
  | .or, _ => paren ("or" :: as ())
  | .fails o, _ => s!"{paren (pure o :: as ())} fails"
  | .result _ (some p) f, _ => paren (if p = y.self then f :: as () else "contract-call?" :: principal y p :: f :: as ())
  | .loop _ what f, _ => paren (what :: plain f :: as ())
  | .alias n, _ => s!"long#{n}"
  | .result _ none f, a :: r => paren ("contract-call?" :: term y a :: f :: r.map (term y ·))
  | .result .., _ => ""
  | .unknown n s, _ => if n = 0 then s else paren (s!"unknown#{n}" :: s.quote :: as ())

/-- The source of an expression as `Clarity.Prove.Helper` makes them. -/
partial def expr (y : Names) : Expr → String
  | .lit v => value y v
  | .var n => n
  | .op o es => if bare o then " ".intercalate (op y y.self o) else paren (op y y.self o ++ es.map (expr y))
  | .tuple ns es => s!"\{{", ".intercalate ((ns.zip es).map fun (n, e) => s!"{n}: {expr y e}")}}"
  | .call f es => paren (f :: es.map (expr y))
  | .ite a b c => paren ["if", expr y a, expr y b, expr y c]
  | .matchOpt o n a b => paren ["match", expr y o, n, expr y a, expr y b]
  | e => reprStr e

/-- A condition that holds, or doesn't. -/
partial def fact (y : Names) (t : T) (holds : Bool) : String :=
  if let some (_, n) := y.given.find? (·.1 == t) then if holds then n else paren ["not", n] else
  let two (s flipped : String) (a b : T) := if a.val.isSome then paren [flipped, term y b, term y a] else paren [s, term y a, term y b]
  match t.head, t.args, holds with
  | .op .lt, [a, b], true => two "<" ">" a b
  | .op .lt, [a, b], false => two ">=" "<=" a b
  | .op .le, [a, b], true => two "<=" ">=" a b
  | .op .le, [a, b], false => two ">" "<" a b
  | .op .isSome, [a], h => paren [if h then "is-some" else "is-none", term y a]
  | .op .isOk, [a], h => paren [if h then "is-ok" else "is-err", term y a]
  | .op .isEq, [a, b], true => paren ["is-eq", term y a, term y b]
  | .op .isEq, [a, b], false => paren ["not", paren ["is-eq", term y a, term y b]]
  | .op .not, [a], h => fact y a !h
  | .and, ts, false => paren ("or" :: ts.map (fact y · false))
  | .or, ts, false => paren ("and" :: ts.map (fact y · false))
  | .fails _, _, false => s!"not {term y t}"
  | _, _, true => term y t
  | _, _, false => paren ["not", term y t]
end

def errName : Err → String
  | .overflow => "overflow" | .underflow => "underflow" | .divByZero => "division by zero" | .unwrapPanic => "panic"
  | .arithmetic => "arithmetic" | .supply => "over the maximum supply" | .check => "failed check" | .badName => "bad name"

def asset (y : Names) : Asset → String
  | .stx => "STX"
  | .ft p t | .nft p t => if p = y.self then t else s!"{y.short p}.{t}"

def act (y : Names) : Act → String
  | .move a w s d => s!"{term y w} {asset y a} from {term y s} to {term y d}"
  | .mint a w d => s!"mints {term y w} {asset y a} for {term y d}"
  | .burn a w s => s!"burns {term y w} {asset y a} of {term y s}"
  | .call _ f as (some loop) => paren (loop :: plain f :: as.map (term y))
  | .call (some p) f as _ => paren (if p = y.self then f :: as.map (term y) else principal y p :: f :: as.map (term y))
  | .call none f (c :: as) _ => s!"{paren (term y c :: f :: as.map (term y))}"
  | .call .. => ""

/-- What is written to variables and maps. Balances and owners follow from what moves. -/
def writes (y : Names) (o : Outcome) : List String :=
  -- the log has the newest first, and only that counts. What an unfollowed step may have changed since isn't known
  let last := o.store.log.takeWhile (!· matches .unseen _)
  let step (seen : List (Cell × Option T) × List Cell × List String) : Entry → List (Cell × Option T) × List Cell × List String
    | .set c k v =>
      if seen.2.1.contains c || seen.1.any fun (d, l) => d = c && l == k then seen else
      let s? : Option String := match c, k with
        | .var p n, _ => some (paren (op y p (.varSet n .nil) ++ [term y v]))
        | .map p n, some k => some <| match v.view with
          | .none => paren (op y p (.mapDelete n .nil) ++ [term y k])
          | _ => paren (op y p (.mapSet n .nil .nil) ++ [term y k, term y (innerT v)])
        | _, _ => none
      ((c, k) :: seen.1, seen.2.1, s?.toList ++ seen.2.2)
    | .blur _ cs => (seen.1, cs ++ seen.2.1, seen.2.2)
    | .unseen _ | .start _ => seen
  (last.foldl step ([], [], [])).2.2

def conditions (y : Names) (fs : List Fact) : List String := fs.map fun f => fact y f.t f.holds

/-- Several ways to one outcome: what they have in common, and then each. -/
def ways (y : Names) (l : List (List Fact)) : List String :=
  let all := (l.map (conditions y)).eraseDups
  match all with
  | [] => []
  | [one] => one
  | first :: rest =>
    let common := first.filter fun s => rest.all (·.contains s)
    let own := (all.map (·.filter (!common.contains ·))).eraseDups
    if own.any (·.isEmpty) then common else
    let one := paren ("or" :: own.map fun | [s] => s | l => paren ("and" :: l))
    if one.length ≤ 100 then common ++ [one] else
    let most := 12
    common ++ "one of" :: ((own.take most).map ("- " ++ " and ".intercalate ·) ++ if most < own.length then [s!"- {own.length - most} more, which --json has"] else [])

/-- Abort by abort, only what sets it off. -/
def aborts (y : Names) (os : List Outcome) : List (String × String) :=
  (os.flatMap fun o => match o.result with
    | .abort e => o.triggers.map fun | some f => (errName e, s!"when {fact y f.t f.holds}") | none => (errName e, "always")
    | _ => []).eraseDups

/-- The term for what step `n` gives, if it is there. -/
partial def _root_.Clarity.Explore.T.find (t : T) (n : Nat) : Option T :=
  if (match t.head with | .result m .. | .loop m .. => m == n | _ => false) then some t else t.args.findSome? (·.find n)
def _root_.Clarity.Explore.Explored.used (e : Explored) (n : Nat) : Option T :=
  let all := (e.outcomes.flatMap fun o => o.when_.flatMap (·.map (·.t)) ++ (match o.result with | .val t | .ret t => [t] | .abort _ => []) ++
    o.store.log.flatMap fun | .set _ k v => k.toList ++ [v] | _ => []) ++ e.long.map (·.2) ++ e.names.map (·.1) ++ e.steps.flatMap (·.args)
  all.findSome? (·.find n)

/-- Names for the terms, longer ones first, so that a name is used where it says the most. -/
def naming (short : Principal → String) (self : Principal) (e : Explored) : Names × List (String × T) := Id.run do
  let mut y : Names := { short, self }
  let mut out : List (String × T) := []
  for (t, c) in e.names do
    let s := match c with
      | .let_ n => n
      | .fn f as => paren (f :: as.map (term y ·))
    if 90 < s.length then continue
    -- a function that is called can use a name again
    let same := ((e.params ++ out.map (·.1)).filter fun x => x = s || x.startsWith (s ++ "'")).length
    let s := s.pushn '\'' same
    y := { y with given := y.given ++ [(t, s)] }
    out := out ++ [(s, t)]
  -- what a step gives is written out once
  for st in e.steps do
    if let some t := e.used st.n then
      let s := s!"result#{st.n}"
      y := { y with given := y.given ++ [(t, s)] }
      out := out ++ [(s, t)]
  for (n, t) in e.long do
    let s := s!"long#{n}"
    y := { y with given := y.given ++ [(app (.alias n) [], s)] }
    out := out ++ [(s, t)]
  return (y, out)

/-- Those names that the lines above use, and those that these use in turn. -/
partial def used (y : Names) (all : List (String × T)) (roots : List T) : List (String × T) :=
  let rec find (t : T) (top : Bool) (seen : List String) : List String :=
    match (if top then none else y.given.find? (·.1 == t)) with
    | some (_, n) => if seen.contains n then seen else match all.lookup n with
      | some u => find u true (n :: seen)
      | none => seen
    | none => t.args.foldl (fun seen a => find a false seen) seen
  let names := roots.foldl (fun seen t => find t false seen) []
  all.filter (names.contains ·.1)

def roots (e : Explored) (listed : List (Outcome × List (List Fact))) : List T := listed.flatMap (fun (_, ws) => ws.flatMap (·.map (·.t))) ++ e.outcomes.flatMap fun o =>
  (match o.result with | .val t | .ret t => [t] | .abort _ => []) ++
  (match o.result with
    | .abort _ => o.triggers.filterMap (·.map (·.t))
    | _ => []) ++
  (match o.result with
    | .abort _ => []
    | _ => o.store.acts.flatMap (fun | .move _ a b c => [a, b, c] | .mint _ a b | .burn _ a b => [a, b] | .call _ _ as _ => as) ++
      o.store.log.flatMap fun | .set (.var ..) k v | .set (.map ..) k v => k.toList ++ [if v.view matches .some _ then innerT v else v] | _ => [])

def lines (short : Principal → String) (self : Principal) (e : Explored) : List String :=
  let (y, names) := naming short self e
  let part (head : String) (l : List String) : List String := l.zipIdx.map fun (s, i) => s!"      {pad 7 (if i = 0 then head else "")}{s}"
  let listed := e.inOrder
  let ends := listed.flatMap fun (o, ws) => match o.result with
    | .abort _ => []
    | .val t | .ret t =>
      let w := ways y ws
      let when_ := if w.isEmpty then [if listed.length = 1 then "      always" else "      otherwise"] else part "when" w
      let (calls, moves) := o.store.acts.reverse.partition (· matches .call ..)
      s!"    {term y t}" :: (when_ ++ part "writes" (writes y o) ++ part "moves" (moves.map (act y)) ++ part "calls" (calls.map (act y)))
  let abort := (aborts y e.outcomes).map fun (n, c) => s!"      {n} {c}"
  let known := (used y names (roots e listed)).map fun (n, t) => s!"      {n} = {term y t true}"
  let parts := e.parts.map fun (p, f) => s!"      {if p = self then f else s!"{y.short p}.{f}"}"
  let gaps := e.gaps ++ if e.cut then ["there are more ways to end than it went through"] else []
  ends ++ (if abort.isEmpty then [] else "    aborts" :: abort) ++ (if known.isEmpty then [] else "    where" :: known) ++
    (if parts.isEmpty then [] else "    see also" :: parts) ++ (if gaps.isEmpty then [] else "    not followed" :: gaps.map ("      " ++ ·))

/-- Everything, also what the text leaves out: the whole way to each abort. -/
def json (short : Principal → String) (self : Principal) (e : Explored) : Lean.Json :=
  let (y, names) := naming short self e
  let y := { y with full := true }
  let list (l : List String) : Lean.Json := .arr (l.map .str).toArray
  let one (o : Outcome) : Lean.Json := .mkObj <| (match o.result with
      | .abort r => [("aborts", .str (errName r)), ("trigger", list (o.triggers.map fun | some f => fact y f.t f.holds | none => "always").eraseDups)]
      | .val t | .ret t => [("result", .str (term y t))]) ++
    [("when", .arr (o.when_.map fun fs => list (fs.map fun f => fact y f.t f.holds).eraseDups).toArray)] ++
    match o.result with | .abort _ => [] | _ => [("writes", list (writes y o)), ("moves", list ((o.store.acts.reverse.filter (!· matches .call ..)).map (act y))),
      ("calls", list ((o.store.acts.reverse.filter (· matches .call ..)).map (act y)))]
  .mkObj [("complete", .bool e.complete), ("seeAlso", list (e.parts.map fun (p, f) => s!"{p.text}.{f}")), ("notFollowed", list e.gaps), ("stopped", .bool e.cut), ("outcomes", .arr (e.outcomes.map one).toArray),
    ("where", .mkObj (names.map fun (n, t) => (n, .str (term y t true))))]

/-! ## What `clarity post-conditions` prints -/

def verb : Much → String
  | .sum _ true => "sends exactly" | .sum _ false => "sends at most" | .item _ true => "sends" | .item _ false => "may send"
def terms : Much → List T
  | .sum tops _ => tops | .item t _ => [t]
def _root_.Clarity.Explore.Payment.changes (p : Payment) : Bool := p.payer.changes || (terms p.much).any T.changes

/-- Payers of one token that can turn out to be the same address. -/
def together (y : Names) (ps : List Payment) : List String :=
  ((ps.zipIdx.flatMap fun (a, i) => (ps.drop (i + 1)).filterMap fun b =>
    if a.asset = b.asset && a.payer != b.payer && a.much matches .sum .. && maybeSame a.payer b.payer then
      some s!"if {term y b.payer} is {term y a.payer}, add up what both send of {asset y a.asset}" else none)).eraseDups

/-- The names that the source gives to parts of these terms, with what each stands for. -/
def meanings (short : Principal → String) (self : Principal) (x : Payments) : Names × List String :=
  let (y, names) := naming short self x.from_
  let named := used y names (x.list.flatMap fun p => p.payer :: terms p.much)
  (y, named.map fun (n, t) => s!"{n} = {term y t true}")

def payments (short : Principal → String) (self : Principal) : Except String Payments → List String
  | .error why => [s!"    no suggestion: {why}"]
  | .ok x => if !x.succeeds then ["    it never succeeds"] else if x.list.isEmpty then ["    nothing moves"] else
    let (y, where_) := meanings short self x
    let rows := x.list.map fun p => (term y p.payer, verb p.much, asset y p.asset, p)
    let wide (f : String × String × String × Payment → String) := (rows.map (f · |>.length)).foldl max 0
    let line := fun (r : String × String × String × Payment) =>
      let p := r.2.2.2
      let what := match terms p.much with | [t] => term y t | ts => s!"the largest of {", ".intercalate (ts.map (term y ·))}"
      s!"    {pad (wide (·.1)) r.1}  {pad (wide (·.2.1)) r.2.1}  {what} {r.2.2.1}{if p.changes then "  (read before signing)" else ""}"
    rows.map line ++ (together y x.list).map ("    " ++ ·) ++ (if where_.isEmpty then [] else "    where" :: where_.map ("      " ++ ·))

def paymentsJson (short : Principal → String) (self : Principal) : Except String Payments → Lean.Json
  | .error why => .mkObj [("noSuggestion", .str why)]
  | .ok x =>
    let (y, names) := naming short self x.from_
    let y := { y with full := true }
    let list (l : List String) : Lean.Json := .arr (l.map .str).toArray
    let full : Asset → String | .stx => "STX" | .ft p t | .nft p t => s!"{p.text}::{t}"
    let one (p : Payment) : Lean.Json := .mkObj <| [("payer", .str (term y p.payer)), ("asset", .str (full p.asset)), ("readBeforeSigning", .bool p.changes)] ++ match p.much with
      | .sum tops exact => [("condition", .str (if exact then "exactly" else "at most")), ("largestOf", list (tops.map (term y ·)))]
      | .item t always => [("condition", .str (if always then "sends" else "may send")), ("item", .str (term y t))]
    .mkObj [("succeeds", .bool x.succeeds), ("payments", .arr (x.list.map one).toArray), ("addUp", list (together y x.list)),
      ("where", .mkObj ((used y names (x.list.flatMap fun p => p.payer :: terms p.much)).map fun (n, t) => (n, .str (term y t true))))]

end Show
