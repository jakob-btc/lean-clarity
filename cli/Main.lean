import Clarity.Effects
import Clarity.Parse

/-!
# The command `clarity`

`lake exe clarity Clarinet.toml` says which contracts of a project the model can run, and why not the others, with the line.
For each public function it lists everything that the function could change, whoever calls it.
-/
open Clarity

structure Source where
  name : String
  path : String
  version : Option Nat

structure Options where
  files : List String := []
  deployer : String := "ST1PQHQKV0RJXZFY1DGX8MNSNYVE3VGZJSRTPGZGM"
  version : Option Nat := none
  lean : Bool := false
  json : Bool := false

def usage := "usage: clarity [--deployer SP…] [--clarity 1-7] [--lean | --json] <Clarinet.toml | contract.clar …>

Says which contracts the model can run, and what each public function could change.
  --clarity    the version of contracts for which the project names none
  --lean       print the start of a proof file for the contracts instead
  --json       print the result as JSON"

partial def options (o : Options) : List String → Except String Options
  | [] => if o.files.isEmpty then .error usage else .ok { o with files := o.files.reverse }
  | "--deployer" :: a :: rest => options { o with deployer := a } rest
  | "--clarity" :: v :: rest => match v.toNat? with
    | some v => options { o with version := some v } rest
    | none => .error usage
  | "--lean" :: rest => options { o with lean := true } rest
  | "--json" :: rest => options { o with json := true } rest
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
      if inside then out := ⟨(unquote (name.drop 10).toString), "", none⟩ :: out
    else if inside then
      if let [key, value] := (line.splitOn "=").map (fun x : String => x.trimAscii.toString) then
        let value : String := unquote (value.takeWhile (· != '#')).trimAscii.toString
        if let c :: rest := out then
          if key == "path" then out := { c with path := (dir / (value : System.FilePath)).toString } :: rest
          if key == "clarity_version" then out := { c with version := value.toNat? } :: rest
  return out.reverse

def sources (o : Options) : IO (List Source) := do
  return (← o.files.mapM fun f => do
    if f.endsWith ".toml" then return project ((f : System.FilePath).parent.getD ".") (← IO.FS.readFile f)
    return [⟨(f : System.FilePath).fileStem.getD f, f, none⟩]).flatten

/-- A contract by its name alone, if it has the project's own address. -/
def short (deployer : Principal) : Principal → String
  | .contract c n => if .standard c = deployer then n else (Principal.contract c n).text
  | p => p.text

def cellText (deployer self : Principal) (c : Cell) : String :=
  let of (p : Principal) (n : String) := if p = self then n else s!"{short deployer p}.{n}"
  match c with
  | .var p n => s!"variable {of p n}"
  | .map p n => s!"map {of p n}"
  | .ft p t => s!"balances of {of p t}"
  | .supply p t => s!"supply of {of p t}"
  | .nft p t => s!"owners of {of p t}"
  | .stx => "STX balances"

structure Effect where
  fn : String
  changes : List String
  /-- Whether the list is certainly complete. -/
  complete : Bool

def effects (deployer : Principal) (w : World) (c : Contract) : List Effect :=
  c.fns.filterMap fun (n, f) =>
    if f.kind = .pub then
      let cells := cellsWritten w c.id n
      some ⟨n, cells.map (cellText deployer c.id), changesOnly w c.id n cells⟩
    else none

def main (args : List String) : IO UInt32 := do
  let fail (e : String) : IO UInt32 := do IO.eprintln e; return 2
  let o ← match options {} args with
    | .ok o => pure o
    | .error e => return ← fail e
  let deployer ← match Parse.contractId o.deployer with
    | .ok p => pure p
    | .error e => return ← fail e
  let all ← try sources o catch e => return ← fail e.toString
  if all.isEmpty then return ← fail "no contracts found"
  let mut loaded : List (Source × Except String Contract) := []
  for s in all do
    let src ← try IO.FS.readFile s.path catch e => return ← fail e.toString
    let result := do
      let some v := s.version <|> o.version | throw "which Clarity version? Give clarity_version in Clarinet.toml, or --clarity"
      Parse.contract (← Parse.contractId s!"{o.deployer}.{s.name}") v src
    loaded := loaded ++ [({ s with version := s.version <|> o.version }, result)]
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
        IO.println s!"clarity_contract {n} from \"{s.path}\" at \"{o.deployer}.{s.name}\" version {s.version.getD 4}"
      else IO.println s!"-- {s.name} can't be loaded"
    IO.println s!"clarity_world world := [{", ".intercalate names}]"
    return 0
  let told := results.map fun (s, r) => (s, r.map (effects deployer world))
  if o.json then
    IO.println <| (Lean.Json.arr (told.map fun (s, r) => Lean.Json.mkObj ([("contract", .str s.name), ("path", .str s.path)] ++ match r with
      | .error e => [("error", .str e)]
      | .ok es => [("functions", .mkObj (es.map fun e =>
          (e.fn, .mkObj [("changes", .arr (e.changes.map .str).toArray), ("complete", .bool e.complete)])))])).toArray).pretty
  else for (s, r) in told do match r with
    | .error e => IO.println s!"✗ {s.name} ({s.path}): {e}"
    | .ok es =>
      IO.println s!"✓ {s.name} (Clarity {s.version.getD 0})"
      for e in es do
        let what := if e.changes.isEmpty then "nothing" else ", ".intercalate e.changes
        IO.println s!"    {e.fn} can change {what}{if e.complete then "" else ", and more: it calls a contract that isn't here, or through a trait"}"
  return if told.all (·.2.toOption.isSome) then 0 else 1
