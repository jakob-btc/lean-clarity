import Clarity.Helpers
import Clarity.Report
import Clarity.Parse
import Show
import Clarity.Write

/-!
# The command `clarity`

`lake exe clarity check Clarinet.toml` says which contracts of a project the model can run, and why not the others, with the line.
For each public function it says who can call it, whose money it can move, and what it could change.
-/
open Clarity Report

structure Source where
  name : String
  path : String
  version : Option Nat
  /-- One that the project depends on: it is read, but not reported. -/
  needed : Bool := false

structure Options where
  files : List String := []
  deployer : String := "ST1PQHQKV0RJXZFY1DGX8MNSNYVE3VGZJSRTPGZGM"
  version : Option Nat := none
  lean : Bool := false
  json : Bool := false
  explore : Bool := false
  prove : Bool := false
  payments : Bool := false
  runs : Option Nat := none
  /-- Only these functions, each as `contract.function` or by its name alone. -/
  only : List String := []
  /-- The folder for a proof that Lean checks. -/
  proof : Option String := none

/-- The same as in `lakefile.toml`. -/
def version := "0.6.0"

def usage := "usage: clarity check [--deployer SP…] [--clarity 1-7] [--json] <Clarinet.toml | contract.clar …>
       clarity explore [--deployer SP…] [--clarity 1-7] [--json] [--function name] <Clarinet.toml | contract.clar …>
       clarity prove   [--deployer SP…] [--clarity 1-7] [--json] <Clarinet.toml | contract.clar …>
       clarity post-conditions [--deployer SP…] [--clarity 1-7] [--json] [--function name] <Clarinet.toml | contract.clar …>
       clarity --lean  [--deployer SP…] [--clarity 1-7] <Clarinet.toml | contract.clar …>

check says which contracts the model can run, and for each public function who can call it, whose tokens and STX it can move,
which settings it can choose, and everything it could change.
explore says how each function can end: the results, when each comes about, what is then written and moved, and what aborts.
prove (experimental) tries to show that properties always hold, or to find calls that break them. A property is a read-only function
whose name starts with invariant-, in the contract or in contract.tests.clar beside contract.clar. It must always return true.
Or a private one whose name starts with test-, which must never return an error. See https://github.com/jakob-btc/lean-clarity/blob/main/docs/guide.md
post-conditions (experimental) suggests post-conditions for a transaction that calls a function: who sends which token, and how much.
  --function   for explore, post-conditions and --proof: only this one, as contract.function or by its name alone; can be given again for more
  --lean       print the start of a proof file for the contracts instead
  --deployer   the address of contracts whose file isn't named after their full address
  --clarity    the version of contracts for which the project names none
  --proof      for prove: write Lean proofs for what is proved into this folder, and have Lean check them; needs Lean, and `lake exe clarity`.
               A new folder, or one from before, inside the current one
  --runs       for prove: try this many random runs on every property, those it proves included; 0 for none
  --json       print the result as JSON"

partial def options (o : Options) : List String → Except String Options
  | [] => if o.files.isEmpty then .error usage else .ok { o with files := o.files.reverse }
  | "--deployer" :: a :: rest => options { o with deployer := a } rest
  | "--clarity" :: v :: rest => match v.toNat? with
    | some v => options { o with version := some v } rest
    | none => .error usage
  | "--lean" :: rest => options { o with lean := true } rest
  | "--proof" :: d :: rest => options { o with proof := some d } rest
  | "--json" :: rest => options { o with json := true } rest
  | "--function" :: f :: rest => options { o with only := o.only ++ [f] } rest
  | "check" :: rest => options o rest
  | "explore" :: rest => options { o with explore := true } rest
  | "post-conditions" :: rest => options { o with payments := true } rest
  | "--runs" :: n :: rest => match n.toNat? with
    | some n => options { o with runs := some n } rest
    | none => .error usage
  | "prove" :: rest => options { o with prove := true } rest
  | f :: rest => if f.startsWith "-" then .error usage else options { o with files := f :: o.files } rest

def unquote (s : String) : String := (s.replace "\"" "").replace "'" ""

/-- The contracts of a `Clarinet.toml`: its tables `[contracts.name]`, with a path and a version. This is not a full TOML reader. -/
def project (dir : System.FilePath) (toml : String) : List Source := Id.run do
  let mut out : List Source := []
  let mut inside := false
  for line in toml.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.startsWith "[" then
      let name := ((line.drop 1).takeWhile (· != ']')).toString
      inside := name.startsWith "contracts."
      if inside then out := ⟨(unquote (name.drop 10).toString), "", none, false⟩ :: out
    else if inside then
      if let [key, value] := (line.splitOn "=").map (fun x : String => x.trimAscii.toString) then
        let value : String := unquote (value.takeWhile (· != '#')).trimAscii.toString
        if let c :: rest := out then
          if key == "path" then out := { c with path := (dir / (value : System.FilePath)).toString } :: rest
          if key == "clarity_version" then out := { c with version := value.toNat? } :: rest
  return out.reverse

/-- A contract from its file. `clarinet` puts one with its version next to each contract that it downloads. -/
def ofFile (path : System.FilePath) (needed : Bool) : IO Source := do
  let about := path.withExtension "json"
  let text ← if ← about.pathExists then IO.FS.readFile about else pure ""
  let version := match (Lean.Json.parse text).bind (·.getObjValAs? String "clarity_version") with
    | .ok v => (v.drop "Clarity".length).toNat?
    | .error _ => none
  return ⟨path.fileStem.getD path.toString, path.toString, version, needed⟩

/-- The contracts that `clarinet` has downloaded for a project. -/
def requirements (dir : System.FilePath) : IO (List Source) := do
  let cache := dir / ".cache" / "requirements"
  unless ← cache.isDir do return []
  let files := (← cache.readDir).filter (·.path.extension = some "clar")
  (files.qsort (·.fileName < ·.fileName)).toList.mapM fun f => ofFile f.path true

def sources (o : Options) : IO (List Source) := do
  return (← o.files.mapM fun f => do
    unless f.endsWith ".toml" do return [← ofFile f false]
    let dir := (System.FilePath.mk f).parent.getD "."
    return project dir (← IO.FS.readFile f) ++ (← requirements dir)).flatten

/-! ## In words -/

structure Style where
  world : World
  self : Principal

/-- A contract by its name alone, if no other one here has that name. -/
def Style.short (y : Style) : Principal → String
  | p@(.contract _ n) =>
    let same := y.world.filter fun c => match c.id with | .contract _ m => m = n | _ => false
    if same.length = 1 && same.any (·.id = p) then n else p.text
  | p => p.text

def Style.name (y : Style) (p : Principal) (n : String) : String := if p = y.self then n else s!"{y.short p}.{n}"

def Style.cell (y : Style) : Cell → String
  -- the loader names a constant that is read while the contract is deployed so
  | .var p n => if n.endsWith "#" then s!"constant {y.name p (n.dropEnd 1).toString}" else s!"variable {y.name p n}"
  | .map p n => s!"map {y.name p n}"
  | .ft p t => s!"balances of {y.name p t}"
  | .supply p t => s!"supply of {y.name p t}"
  | .nft p t => s!"owners of {y.name p t}"
  | .stx => "STX balances"

def Style.source (y : Style) : Origin → String
  | .caller => "the caller"
  | .arg n => s!"argument {n}"
  | .cell c => y.cell c
  | .fixed => "a fixed value"
  | .other => "another contract or the chain"

def Style.guard (y : Style) : Who × Guard → String
  | (who, G) =>
    let who := match who with | .sender => "tx-sender" | .caller => "contract-caller" | .either => "tx-sender or contract-caller"
    let keys := G.keys.map fun
      | .var p n => s!"is {y.cell (.var p n)}"
      | .address p => s!"is {y.short p}"
      | .field p n f => s!"is {f} of {y.cell (.var p n)}"
      | .listed p n => s!"is in the list {y.name p n}"
      | .entry p m => s!"has an entry in {y.cell (.map p m)}"
      | .flag p m => s!"is true in {y.cell (.map p m)}"
      | .entryField p m f => s!"has {f} = true in {y.cell (.map p m)}"
      | .on p n => s!"finds {y.cell (.var p n)} on"
    let keys := if keys.isEmpty then [] else [s!"{who} {" or ".intercalate keys}"]
    "only if " ++ " or ".intercalate (keys ++ G.checks.map fun (p, f) => s!"{y.name p f} accepts {who}")

/-- A function that isn't here. -/
def Style.unseen (y : Style) (f : String) : Option Principal → String
  | some p => s!"{y.short p}.{f}"
  | none => s!"{f} of a contract that the caller names"

def Style.pays (y : Style) : Payer × Asset → String
  | (payer, a) =>
    let owner := match payer with
      | .contract p => if p = y.self then "the contract" else y.short p
      | .from_ l => s!"an address from {if l.isEmpty then "the source" else " and ".intercalate (l.map y.source)}"
    match a with
    | .stx => s!"STX of {owner}"
    | .ft p t | .nft p t => s!"{y.name p t} of {owner}"
    | .unseen (some p) => s!"tokens of {y.short p}, of {owner}"
    | .unseen none => s!"tokens that the caller names, of {owner}"
    | .any p f => s!"anything of {owner}, through {y.unseen f p}"

def Style.who (y : Style) (a : Findings) : List String :=
  if a.never then ["nobody: it never succeeds"] else
  if !a.guards.isEmpty then
    a.guards.map y.guard ++ if a.assumes then ["if each contract passed to it is one of those read here"] else []
  else
  if a.asks.isEmpty then ["anyone"] else [s!"anyone, as far as this can tell. It checks the caller against {", ".intercalate (a.asks.map y.source)}"]

/-- The lines about one function: a heading, and what belongs under it. -/
def Style.lines (y : Style) (a : Findings) : List (String × List String) := [
  ("who", y.who a),
  ("moves", a.pays.map y.pays),
  ("mints", a.mints.map fun | .supply p t | .nft p t => y.name p t | c => y.cell c),
  ("acts", a.acts.map fun (q, p, f) => s!"as {if q = y.self then "the contract" else y.short q} in {y.unseen f p}"),
  ("chooses", a.sets.map y.cell),
  ("shifts", a.shifts.map y.cell),
  ("changes", a.changes.map y.cell),
  ("unsure", if a.complete then [] else ["it calls a contract that isn't here, or that the caller names, so it may move and change more"])]

def Style.json (y : Style) (opened : List Cell) (a : Findings) : Lean.Json :=
  let list (l : List String) : Lean.Json := .arr (l.map .str).toArray
  .mkObj <| [("look", .bool (a.look opened)), ("neverSucceeds", .bool a.never), ("onlyFor", list (a.guards.map y.guard)), ("assumesKnownContracts", .bool a.assumes),
    ("comparesCallerWith", list (a.asks.map y.source))] ++
    ((y.lines a).drop 1 |>.dropLast).map (fun (h, l) => (h, list l)) ++ [("complete", .bool a.complete)]

def answers (w : World) (c : Contract) : List (String × Findings) :=
  c.fns.filterMap fun (n, f) => if f.kind = .pub then some (n, report w c.id n) else none

def explore_ (o : Options) (world : World) (results : List (Source × Except String Contract)) : IO UInt32 := do
  let wanted (s : Source) (f : String) := o.only.isEmpty || o.only.contains f || o.only.contains s!"{s.name}.{f}"
  let mut found := false
  let mut all : List Lean.Json := []
  for (s, r) in results do match r with
    | .error e =>
      if o.json then all := all ++ [.mkObj [("contract", .str s.name), ("error", .str e)]] else IO.println s!"✗ {s.name} ({s.path}): {e}\n"
    | .ok c =>
      let y : Style := { world, self := c.id }
      let fns := c.fns.filter fun (f, fd) => wanted s f && (fd.kind = .pub || !o.only.isEmpty)
      unless fns.isEmpty do
        found := true
        let told := (Explore.exploreAll world (fns.map fun (f, _) => (c.id, f))).filterMap fun ((p, f), e) => (world.find p f).map fun fd => (p, f, fd, e)
        let (own, parts) := (told.take fns.length, told.drop fns.length)
        if o.json then
          let list (key : Principal → String → String) (l : List (Principal × String × FnDef × Explore.Explored)) : Lean.Json :=
            .mkObj (l.map fun (p, f, _, e) => (key p f, Show.json y.short p e))
          all := all ++ [.mkObj [("contract", .str s.name), ("functions", list (fun _ f => f) own), ("parts", list (fun p f => s!"{p.text}.{f}") parts)]]
        else
          IO.println s.name
          for (p, f, fd, e) in told do
            IO.println s!"  {Show.paren (f :: fd.params)}{if p = c.id then "" else s!" of {y.short p}"}"
            for l in Show.lines y.short p e do IO.println l
            IO.println ""
  if o.json then IO.println (Lean.Json.arr all.toArray).pretty
  if !o.only.isEmpty && !found then IO.eprintln "no such function"; return 2
  return if results.all (·.2.toOption.isSome) then 0 else 1

def payments_ (o : Options) (world : World) (results : List (Source × Except String Contract)) : IO UInt32 := do
  let mut found := false
  let mut all : List Lean.Json := []
  for (s, r) in results do match r with
    | .error e => if o.json then all := all ++ [.mkObj [("contract", .str s.name), ("error", .str e)]] else IO.println s!"✗ {s.name} ({s.path}): {e}\n"
    | .ok c =>
      let y : Style := { world, self := c.id }
      let fns := c.fns.filter fun (f, fd) => fd.kind = .pub && (o.only.isEmpty || o.only.contains f || o.only.contains s!"{s.name}.{f}")
      unless fns.isEmpty do
        found := true
        let told := (fns.zip (Explore.paymentsAll world c.id (fns.map (·.1)))).map fun ((f, fd), _, x) => (f, fd, x)
        if o.json then all := all ++ [.mkObj [("contract", .str s.name), ("functions", .mkObj (told.map fun (f, _, x) => (f, Show.paymentsJson y.short c.id x)))]]
        else
          IO.println s.name
          -- those that move nothing need no more than their name
          let (idle, rest) := told.partition fun (_, _, x) => match x with | .ok x => x.succeeds && x.list.isEmpty | _ => false
          for (f, fd, x) in rest do
            IO.println s!"  {Show.paren (f :: fd.params)}"
            for l in Show.payments y.short c.id x do IO.println l
          unless idle.isEmpty do IO.println s!"  nothing moves in {", ".intercalate (idle.map (·.1))}"
          IO.println ""
  if o.json then IO.println (Lean.Json.arr all.toArray).pretty
  if !o.only.isEmpty && !found then IO.eprintln "no such public function"; return 2
  return if results.all (·.2.toOption.isSome) then 0 else 1

/-- What Lean said of the proofs: the properties that it confirms, or why there are none. -/
abbrev Confirmed := Except String (List Prove.Property)

/-- Only a folder that is new, empty or from an earlier run: nothing else may be overwritten. -/
def clear (dir : String) : IO (Option String) := do
  if (System.FilePath.mk dir).isAbsolute || (dir.splitOn "/").contains ".." then return some "--proof takes a folder inside the current one, written without `..`"
  let at_ : System.FilePath := dir
  if ← at_.pathExists then
    unless ← at_.isDir do return some s!"{dir} isn't a folder"
    let ours ← if ← (at_ / "Proof.lean").pathExists then do pure (decide (((← IO.FS.readFile (at_ / "Proof.lean")).splitOn Write.mark).length > 1)) else pure false
    if !(← at_.readDir).isEmpty && !ours then return some s!"{dir} has other files in it; give --proof a new folder"
  IO.FS.createDirAll dir
  IO.FS.writeFile (at_ / "Proof.lean") s!"-- {Write.mark}: nothing was proved\n"
  if ← (at_ / "lean.txt").pathExists then IO.FS.removeFile (at_ / "lean.txt")
  return none

/-- A state to deploy in, which `Reached` allows: only the deployers have STX. -/
def start (w : World) : State :=
  let who := (w.map fun c => match c.id with | .contract a _ => Principal.standard a | p => p).eraseDups
  { Prove.first with stx := fun p => if who.contains p then 100000000000000 else 0, stxSupply := 100000000000000 * who.length }

/-- Write the proof for these properties and helpers into a folder, and have Lean check it. `texts` are the contracts as they were read, with their tests. -/
def confirm (dir : String) (world : World) (texts : List (Principal × Nat × String)) (proved : List Prove.Property) (helpers : List Prove.Helper) : IO Confirmed := do
  let mut hs : List Prove.Helper := []
  -- to Lean, a `sum-of-` is what the source says
  for h in helpers do unless Prove.asksSum world h.self h.fn.body || hs.any fun g => g.self = h.self && Write.sameFn g.fn h.fn do hs := hs ++ [h]
  let names := world.map (·.id.text.toLower)
  if names.eraseDups.length < names.length then return .error "the names of two contracts differ only in upper and lower case"
  let mut files : List Write.File := []
  let mut again : World := []
  for c in Prove.inOrder world do
    let some (_, v, src) := texts.find? (·.1 = c.id) | continue
    -- every name in full, and without the short name for its own address, which needs Clarity 4
    let body (h : Prove.Helper) : String :=
      let s := Show.expr { short := Principal.text, self := .standard 0, exact := true } h.fn.body
      if v < 3 then s.replace "tenure-height" "block-height" else s
    let mine := (hs.zipIdx 1).filter (·.1.self = c.id) |>.map fun (h, i) =>
      s!"\n(define-read-only (invariant-helper-{i}-of-clarity-prove{String.join ((h.fn.params.zip h.fn.types).map fun (n, t) => s!" ({n} {Prove.typeText t})")})\n  {body h})\n"
    -- one that can't be written down is left out, and then Lean says what doesn't hold without it
    let text := src ++ String.join (mine.filter fun h => (Parse.contract c.id v (src ++ h)).toOption.isSome)
    let path := s!"{dir}/{c.id.text}.clar"
    IO.FS.writeFile path text
    files := files ++ [⟨path, c.id, v⟩]
    match Parse.contract c.id v text with
    | .ok k => again := again ++ [k]
    | .error e => return .error s!"{path}: {e}"
  -- what was written must be what was asked about
  for c in world do
    let there := (again.find? (·.id = c.id)).elim [] (·.fns)
    if let some (n, _) := c.fns.find? fun (n, f) => !(lookup there n).any (Write.sameFn f) then return .error s!"{n} of {c.id.text} can't be written down as it is"
  -- otherwise there would be no state to say something about, and every theorem would hold
  unless World.deployAll again 14 again (start again) matches .ok .. do return .error "the model can't deploy the project by itself"
  let given (q : Prove.Property) : Bool := world.any fun c => c.id = q.self && (lookup c.fns q.called).isSome
  let qs := (Prove.properties again).filter fun q => (!q.isTest && !given q) || proved.any fun r => r.self = q.self && r.called = q.called
  let file := s!"{dir}/Proof.lean"
  let start ← IO.monoMsNow
  let mut left := qs
  -- each may rely on the others, so what Lean finds fault with is left out, and the rest is tried again
  while !left.isEmpty do
    let (ps, ds, ts) := Write.theorems again left
    let all := ps ++ ds ++ ts
    let proof := Write.written again files left
    IO.FS.writeFile file proof
    -- with a limit in megabytes, one proof that takes too much fails alone
    let lean ← try IO.Process.spawn { cmd := "lean", args := #["-M", "6000", file], stdin := .null, stdout := .piped, stderr := .inherit } catch _ => return .error "there is no `lean` to run; use `lake exe`"
    let output ← IO.asTask lean.stdout.readToEnd
    let mut code ← lean.tryWait
    while code.isNone && (← IO.monoMsNow) < start + 600000 do IO.sleep 20; code ← lean.tryWait
    if code.isNone then lean.kill; discard lean.wait; return .error "it took more than ten minutes"
    let output ← IO.ofExcept output.get
    IO.FS.writeFile s!"{dir}/lean.txt" output
    if (output.splitOn "the model can't follow one way through").length > 1 then return .error s!"the model can't follow one of the functions, see {dir}/lean.txt"
    if code = some 0 then return .ok (all.filter (Write.accepts output ·.2) |>.map (·.1))
    let bad := Write.faults proof output
    -- if it can't be told which property is at fault, the tests may still pass without any
    if bad.isEmpty then
      if ts.isEmpty || ts.length = all.length then return .error s!"see {dir}/lean.txt"
      left := ts.map (·.1)
    else left := all.filter (!bad.contains ·.2) |>.map (·.1)
  return .ok []

def isCalled (q : Prove.Property) (f : String) : Bool := f = q.called || f = q.name || f = s!"{q.self.text}.{q.called}"

/-- Exits with 1 if a property is broken or can't be asked about, or if Lean can't be asked as it should, and with 0 if there are only some that it doesn't know about. -/
def prove_ (o : Options) (world : World) (failed : Bool) (texts : List (Principal × Nat × String) := []) : IO UInt32 := do
  if let some dir := o.proof then if let some e ← clear dir then IO.eprintln e; return 2
  let all := Prove.properties world
  if all.isEmpty then IO.eprintln "no properties found"; return 2
  if let some f := o.only.find? fun f => !all.any (isCalled · f) then IO.eprintln s!"no such property: {f}"; return 2
  if let some c := Prove.cannotDeploy world then IO.eprintln s!"{c.text} can never be deployed as it is, so there is nothing to say about its properties"; return 1
  -- with `--runs`, nothing is left out of the proof, and that many runs try to break all of them, as a check on what is proved
  let first := Prove.search world all 1 (o.runs.getD 500)
  let told : List (Prove.Property × Prove.Answer) := Prove.prove world (if o.runs.isSome then [] else first.map (·.1))
  -- nor is there anything to say as long as no state is known
  let told := match Prove.notDeployed world with
    | some c => told.map fun (q, _) => (q, .open_ s!"the deployment of {c.text}, which fails in the first block of the model, with no calls before it" [])
    | none => told
  let left := told.filterMap fun (q, a) => match a with | .proved => none | .unless _ | .open_ .. => if (first.lookup q.name).isSome then none else some q
  -- what users bring, such as a token, is not in the project
  let standIns := Prove.standIns world (Prove.users.getD 1 (.standard 0))
  let there := world ++ standIns.map (·.contract)
  let aimed ← if o.runs = some 0 then pure [] else
    Prove.searchEach there (if o.runs.isSome then all.filter fun q => (first.lookup q.name).isNone else left) (if o.runs.isSome then 1 else 6) 20000 20000
  let broken := first ++ aimed
  let looking := if (Prove.notDeployed world).isSome then [] else Prove.helpAll world (broken.map (·.1)) told
  let start ← IO.monoMsNow
  while (← looking.anyM fun (_, t) => return !(← IO.hasFinished t)) && (← IO.monoMsNow) < start + 120000 do IO.sleep 20
  let mut helped : List (Prove.Property × List Prove.Helper × Prove.Answer) := []
  let mut late := false
  for (q, t) in looking do
    if ← IO.hasFinished t then helped := helped ++ (t.get.map (q, ·)).toList else late := true
  let told : List (Prove.Property × Prove.Answer) := told.map fun (q, a) => (q, ((helped.find? (·.1.name = q.name)).map (·.2.2)).getD a)
  let short : Style := { world := there, self := .standard 0 }
  let names : Show.Names := { short := if o.json then Principal.text else short.short, self := .standard 0, exact := o.json }
  let text (v : Value) : String := Show.value names v
  let wrong := told.filter fun (q, a) => (a matches .proved | .unless _) && (broken.lookup q.name).isSome
  let proved := told.filterMap fun (q, a) => if (a matches .proved) && (broken.lookup q.name).isNone then some q else none
  let asked := proved.filter fun q => q.sums.isEmpty && (o.only.isEmpty || o.only.any (isCalled q))
  let checked : Option Confirmed ← match o.proof with
    | some dir => if asked.isEmpty then pure (some (.ok [])) else some <$> confirm dir world texts asked (helped.flatMap fun (q, hs, _) => if asked.any (·.name = q.name) then hs else [])
    | none => pure none
  let confirmed (q : Prove.Property) : Bool := match checked with | some (.ok l) => l.any fun r => r.self = q.self && r.called = q.called | _ => false
  let number (q : Prove.Property) (t : Explore.T) : String := ((Show.term { names with self := q.self } t).replace s!"{q.name} " "").replace s!"{q.called} " ""
  let helpers (q : Prove.Property) : List Prove.Helper := ((helped.find? (·.1.name = q.name)).map (·.2.1)).getD []
  let with_ (q : Prove.Property) : List (String × Lean.Json) := match helpers q with
    | [] => []
    | hs => [("helpers", .arr (hs.map fun h => .str (Show.expr { names with self := h.self } h.fn.body)).toArray)]
  if o.json then
    IO.println (Lean.Json.arr (all.map fun q =>
      let a := (told.find? (·.1.name = q.name)).map (·.2)
      .mkObj <| [("version", .str version), ("property", .str q.called), ("contract", .str q.self.text)] ++ match broken.lookup q.name, a with
        | some b, _ => [("answer", .str "broken"), ("accounts", .arr (Prove.users.map (.str ·.text)).toArray), ("args", .arr (b.args.map (.str <| text ·)).toArray), ("calls", .arr (b.calls.map fun c =>
            .mkObj [("contract", .str c.target.text), ("fn", .str c.fn), ("args", .arr (c.args.map (.str <| text ·)).toArray), ("sender", .str c.sender.text), ("height", .num c.height)]).toArray)] ++ (match standIns.filter fun s => b.uses s.contract.id with
              | [] => []
              | l => [("standIns", .arr (l.map fun s => .mkObj [("contract", .str s.contract.id.text), ("source", .str s.source)]).toArray)]) ++ (match b.sums there q with
              | [] => []
              | l => [("sums", .arr (l.map fun (x, all) => .mkObj [("name", .str x.name), ("contract", .str x.self.text), ("of", .str x.called), ("args", .arr (all.map fun args => .arr (args.map (.str <| text ·)).toArray).toArray)]).toArray)]) ++ if !q.isTest then [] else
              [("test", .mkObj <| [("sender", .str b.sender.text), ("height", .num b.height)] ++ match b.any with
                | some (f, args) => [("any", .str (Show.paren (f :: args.map text)))]
                | none => [])]
        | none, some .proved => [("answer", .str "proved"), ("lean", .bool (confirmed q))] ++ with_ q
        | none, some (.unless over) => [("answer", .str "proved-unless"), ("unless", .arr (over.map fun (t, most) =>
            .mkObj [("number", .str (number q t)), ("over", .str (toString most))]).toArray)] ++ with_ q
        | none, some (.open_ at_ _) => [("answer", .str "unknown"), ("at", .str at_)]
        | none, none => [("answer", .str "unknown")]).toArray).pretty
  else for q in all do
    match broken.lookup q.name, (told.find? (·.1.name = q.name)).map (·.2) with
    | some b, _ =>
      IO.println s!"✗ {q.name} is broken{if b.args.isEmpty then "" else s!" for {" ".intercalate (b.args.map text)}"}, {if !q.isTest then "" else s!"run by {short.short b.sender}{if 100 < b.height then s!" in block {b.height}" else ""}, "}{match b.any with | some (f, args) => s!"with any-call as {Show.paren (f :: args.map text)}, " | none => ""}{if b.calls.isEmpty then "right after deployment" else "after"}"
      let far := 100 < b.height
      let at_ (h : Nat) := if far then s!" in block {h}" else ""
      for c in b.calls do IO.println s!"    {Show.paren (c.fn :: c.args.map text)} of {short.short c.target}, sent by {short.short c.sender}{at_ c.height}"
      for s in standIns do if b.uses s.contract.id then IO.println s!"    where {short.short s.contract.id} is a simple contract, such as a token, that stands in for those that users bring"
      if b.returns there q then IO.println "    One of these may call back into a function that is still running, which the VM refuses. Check this on the VM."
      for (x, all) in b.sums there q do IO.println s!"    where ({x.name}) adds up {if all.isEmpty then "nothing" else ", ".intercalate ((all.take 12).map fun args => Show.paren (x.called :: args.map text))}{if 12 < all.length then " and others" else ""}"
    | none, some .proved =>
      IO.println s!"✓ {q.name} is proved{if confirmed q then ", and Lean confirms it" else ""}{if (helpers q).isEmpty then "" else ", with the help of"}"
      for h in helpers q do IO.println s!"    {Show.expr { names with self := h.self } h.fn.body}"
    | none, some (.unless over) =>
      IO.println s!"✓ {q.name} is proved, unless a number in the test is too large:"
      let power (n : Int) : String := if n = maxUint then "2^128 - 1" else "2^127 - 1"
      for (t, most) in over do IO.println s!"    {number q t} is more than {power most}"
      unless (helpers q).isEmpty do IO.println "  with the help of"
      for h in helpers q do IO.println s!"    {Show.expr { names with self := h.self } h.fn.body}"
    | none, some (.open_ at_ m) =>
      IO.println s!"? {q.name}: don't know. It couldn't be shown for {at_}{if m.isEmpty then "" else ", if"}"
      for l in ((m.map fun (t, v) => Show.fact { names with self := q.self } t v).filter fun s => !(["tx-sender", "contract-caller", "another sender", "another caller"].any fun who => s.startsWith s!"(not (is-eq {who} ")).take 12 do IO.println s!"    {l}"
    | none, none => pure ()
  if late then IO.eprintln "Stopped looking for helper properties after two minutes, so there may be more to prove."
  let lacking := (world.flatMap fun c => Prove.named c (c.init.map (·.2) ++ c.fns.map (·.2.body))).eraseDups.filter fun p => (world.contract p).isNone
  if !o.json && !lacking.isEmpty && told.any (·.2 matches .open_ ..) then
    IO.println s!"Not in this project, so they may do anything: {", ".intercalate (lacking.map short.short)}"
  if let some (.error e) := checked then IO.eprintln s!"Lean confirms none of them: {e}"
  if !o.json && (proved.any (!confirmed ·) || told.any (·.2 matches .unless _)) then
    IO.println s!"{if checked.isSome && proved.any confirmed then "The others are proved" else "Proved"} by a program that isn't itself proven, for what docs/model.md takes for granted."
  if !o.json && told.any fun (q, a) => q.isTest && (a matches .proved | .unless _) then
    IO.println "A test is proved if it can't fail. A run in which a public function aborts, or that returns (ok false), doesn't count, so a test can't show that a call succeeds."
  for (q, _) in wrong do IO.eprintln s!"{q.name} was proved, and is broken: this is a fault in clarity prove"
  let code : UInt8 := if !wrong.isEmpty then 3 else if failed || !broken.isEmpty || checked matches some (.error _) then 1 else 0
  -- some may still be looking
  if late then (← IO.getStdout).flush; IO.Process.exit code
  return code.toUInt32

def main (args : List String) : IO UInt32 := do
  let fail (e : String) : IO UInt32 := do IO.eprintln e; return 2
  if args = ["--version"] then IO.println version; return 0
  let o ← match options {} args with
    | .ok o => pure o
    | .error e => return ← fail e
  if let .error e := Parse.contractId o.deployer then return ← fail e
  let all ← try sources o catch e => return ← fail e.toString
  let fullName (s : Source) := if (Parse.contractId s.name).toOption.isSome then s.name else s!"{o.deployer}.{s.name}"
  if all.isEmpty then return ← fail "no contracts found"
  let mut kept : List Source := []
  for s in all.filter (!·.needed) ++ all.filter (·.needed) do
    match kept.find? (fullName · = fullName s) with
    | none => kept := kept ++ [s]
    -- the project's own copy counts, and one download is enough
    | some t => unless s.needed do return ← fail s!"{fullName s} is given twice: {t.path} and {s.path}"
  if o.prove && !o.only.isEmpty && o.proof.isNone then return ← fail "for prove, --function only says what --proof is about"
  let mut loaded : List (Source × Except String Contract) := []
  for s in kept do
    let src ← try IO.FS.readFile s.path catch e => return ← fail e.toString
    -- the properties are beside the contract, and become a part of it
    let beside : System.FilePath := (s.path.dropEnd 5).toString ++ ".tests.clar"
    let tests ← if o.prove && (← beside.pathExists) then IO.FS.readFile beside else pure ""
    -- what looks like a property and isn't one
    let odd (all c : Contract) : List String := all.fns.filterMap fun (f, fd) =>
      if f.startsWith "invariant-" && fd.kind != .readOnly then some s!"{f} of {beside} isn't looked at: it has to be read-only"
      else if f.startsWith "test-" && fd.kind != .priv && (lookup c.fns f).isNone then some s!"{f} of {beside} isn't looked at: it has to be private"
      else none
    let result : Except String (Contract × List String) := do
      let some v := s.version <|> o.version | throw "which Clarity version? Give clarity_version in Clarinet.toml, or --clarity"
      let id ← Parse.contractId (fullName s)
      let c ← Parse.contract id v src
      if tests.isEmpty then return (c, odd c c)
      -- public functions for tests aren't deployed
      let all ← Parse.contract id v (src ++ "\n" ++ tests)
      if (all.init.drop c.init.length).any fun (n, e) => n.isNone || !(e.writes id).isEmpty || !(e.calls [] id).isEmpty || !(Prove.named c [e]).isEmpty then throw s!"{beside} runs code when it is deployed, but it never is"
      return ({ all with fns := all.fns.filter fun (f, fd) => fd.kind != .pub || (lookup c.fns f).isSome }, odd all c)
    if o.prove && !s.needed then if let .ok (_, l) := result then for m in l do IO.eprintln m
    loaded := loaded ++ [({ s with version := s.version <|> o.version }, result.map (·.1))]
  let world := loaded.filterMap (·.2.toOption)
  let results := loaded.map fun (s, r) => (s, do let c ← r; c.check world; return c)
  if o.lean then
    IO.println "import Clarity\nopen Clarity\n"
    let mut names : List String := []
    for (s, r) in results do
      if let .ok _ := r then
        let n := String.join ((s.name.splitOn "-").map (·.capitalize))
        let n := if (n.toList.headD ' ').isAlpha then n else "C" ++ n
        names := names ++ [n]
        IO.println s!"clarity_contract {n} from \"{s.path}\" at \"{fullName s}\" version {s.version.getD 4}"
      else IO.println s!"-- {s.name} can't be loaded"
    IO.println s!"clarity_world world := [{", ".intercalate names}]"
    return 0
  for (s, r) in results do if let (true, .error e) := (s.needed, r) then IO.eprintln s!"{s.path} can't be used, so calls to it aren't followed: {e}"
  if o.prove then
    for (s, r) in results do if let (false, .error e) := (s.needed, r) then IO.eprintln s!"✗ {s.name} ({s.path}): {e}"
    let mut texts : List (Principal × Nat × String) := []
    if o.proof.isSome then for (s, r) in results do if let .ok c := r then
      let beside : System.FilePath := (s.path.dropEnd 5).toString ++ ".tests.clar"
      let tests ← if ← beside.pathExists then IO.FS.readFile beside else pure ""
      -- public functions for tests aren't deployed, so nobody can call them
      texts := texts ++ [(c.id, s.version.getD 4, (← IO.FS.readFile s.path) ++ "\n" ++ tests.replace "(define-public" "(define-private")]
    return ← prove_ o (results.filterMap (·.2.toOption)) (results.any fun (s, r) => !s.needed && !r.toOption.isSome) texts
  if o.payments then return ← payments_ o world (results.filter (!·.1.needed))
  if o.explore then return ← explore_ o world (results.filter (!·.1.needed))
  let told := (results.filter (!·.1.needed)).map fun (s, r) => (s, r.map fun (c : Contract) => (({ world, self := c.id } : Style), answers world c))
  let opened := open_ (told.flatMap fun (_, r) => match r with | .ok (_, as) => as.map (·.2) | .error _ => [])
  if o.json then
    IO.println <| (Lean.Json.arr (told.map fun (s, r) => Lean.Json.mkObj ([("contract", .str s.name), ("path", .str s.path)] ++ match r with
      | .error e => [("error", .str e)]
      | .ok (y, as) => [("functions", .mkObj (as.map fun (f, a) => (f, y.json opened a)))])).toArray).pretty
  else
    for (s, r) in told do match r with
      | .error e => IO.println s!"✗ {s.name} ({s.path}): {e}\n"
      | .ok (y, as) =>
        IO.println s!"✓ {s.name} (Clarity {s.version.getD 0})"
        for (f, a) in as do
          IO.println s!"  {f}"
          for (head, l) in y.lines a do
            unless l.isEmpty do IO.println s!"    {head.pushn ' ' (9 - head.length)}{", ".intercalate l}"
        IO.println ""
    let fine := told.flatMap fun (s, r) => match r with
      | .ok (y, as) => as.map fun (f, a) => (s!"{s.name}.{f}", y, a)
      | .error _ => []
    let look := fine.filter (·.2.2.look opened)
    let list (head : String) (l : List (String × Style × Findings)) : IO Unit := unless l.isEmpty do
      IO.println head
      for (f, _) in l do IO.println s!"  {f}"
    list "Places to look. These move money, mint, choose a setting or act for the caller's contract, and have no check of the caller:" (look.filter (·.2.2.asks.isEmpty))
    list "These do too. They check the caller, but this can't confirm the check, or anyone can pass it:" (look.filter (!·.2.2.asks.isEmpty))
    let checks := (fine.flatMap fun (_, _, a) => a.guards.flatMap (·.2.checks)).eraseDups
    unless checks.isEmpty do
      IO.println "Checks that the others rely on. Read what they accept:"
      for (p, g) in checks do
        let used := fine.filter fun (_, _, a) => a.guards.any (·.2.checks.contains (p, g))
        IO.println s!"  {({ world, self := p } : Style).short p}.{g}, in {", ".intercalate (used.map (·.1))}"
  return if told.all (·.2.toOption.isSome) then 0 else 1
