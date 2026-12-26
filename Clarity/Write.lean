import Clarity.Helpers
import Clarity.Auto

/-!
# Writing a proof

`written` is a Lean file that proves properties of a project, for `clarity prove --proof`. Whether they are proved is for Lean to say: this
only writes down which functions there are and what they write. `accepts` reads Lean's answer.
-/
namespace Clarity.Write
open Clarity.Prove

def text (s : String) : String := reprStr s
def name : Principal → String
  | .standard c => s!".standard {c}"
  | .contract c n => s!".contract {c} {text n}"
def fn (f : Fn) : String := s!"({name f.1}, {text f.2})"
def cell : Cell → String
  | .var p n => s!".var ({name p}) {text n}"
  | .map p n => s!".map ({name p}) {text n}"
  | .ft p n => s!".ft ({name p}) {text n}"
  | .supply p n => s!".supply ({name p}) {text n}"
  | .nft p n => s!".nft ({name p}) {text n}"
  | .stx => ".stx"
def list (l : List String) : String := s!"[{", ".intercalate l}]"

/-- Every function that this one calls is in `w`, however deep. -/
partial def staysIn (w : World) (seen : List Fn) (me : Principal) (e : Expr) : Bool :=
  let fn (p : Principal) (f : String) : Bool := seen.contains (p, f) || match w.find p f with
    | some fd => staysIn w ((p, f) :: seen) p fd.body
    | none => w.contract p |>.isNone |> not
  match e with
  | .lit _ | .var _ => true
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b => staysIn w seen me a && staysIn w seen me b
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => staysIn w seen me a && staysIn w seen me b && staysIn w seen me c
  | .ret a | .tryE a | .asSelf a => staysIn w seen me a
  | .op _ es | .tuple _ es => es.all (staysIn w seen me)
  | .call f es | .map f es => fn me f && es.all (staysIn w seen me)
  | .filter f a => fn me f && staysIn w seen me a
  | .fold f a b => fn me f && staysIn w seen me a && staysIn w seen me b
  | .callContract p f es => fn p f && es.all (staysIn w seen me)
  | .callTrait .. => false
  | .asContract _ es b => es.all (staysIn w seen me) && staysIn w seen me b
  | .restrict o _ es b => staysIn w seen me o && es.all (staysIn w seen me) && staysIn w seen me b

/-- Acting as this contract, `e` calls none outside `w`. -/
partial def actsIn (w : World) (me : Principal) : Expr → Bool
  | .lit _ | .var _ => true
  | .let1 _ a b | .seq a b | .unwrapE a b | .unwrapErrE a b | .fold _ a b => actsIn w me a && actsIn w me b
  | .ite a b c | .matchOpt a _ b c | .matchRes a _ b _ c => actsIn w me a && actsIn w me b && actsIn w me c
  | .ret a | .tryE a | .filter _ a => actsIn w me a
  | .op _ es | .tuple _ es | .call _ es | .callContract _ _ es | .callTrait _ _ _ es | .map _ es => es.all (actsIn w me)
  | .asSelf a => staysIn w [] me a
  | .asContract _ es b => es.all (actsIn w me) && staysIn w [] me b
  | .restrict o _ es b => actsIn w me o && es.all (actsIn w me) && actsIn w me b

/-- The contracts as which no other contract is ever called: whoever calls from outside isn't one of these. -/
def inside (w : World) : List Principal := (w.filter fun c => c.fns.all fun x => actsIn w c.id x.2.body).map (·.id)

/-- The functions that can't change these cells. -/
def quiet (w : World) (cells : List Cell) (act : Bool) : List Fn := Id.run do
  let mut fns : List Fn := w.flatMap fun c => c.fns.map fun x => (c.id, x.1)
  for _ in [0:fns.length + 1] do
    let less := fns.filter fun f => allQuiet w cells act [f] || match w.find f.1 f.2 with
      | some fd => fd.body.mild (quietly w cells act fns f.1)
      | none => false
    if less.length = fns.length then break
    fns := less
  return fns

partial def shape : Shape → String
  | .uint => "uint" | .int => "int" | .bool => "bool" | .principal => "principal" | .trait _ => "principal"
  | .buff n => s!"(buff {n})" | .ascii n => s!"(string-ascii {n})" | .utf8 n => s!"(string-utf8 {n})"
  | .opt t => s!"(optional {shape t})" | .resp t u => s!"(response {shape t} {shape u})" | .list n t => s!"(list {n} {shape t})"
  | .nil => "" | .field n t r => "{ " ++ ", ".intercalate (fields (.field n t r)) ++ " }"
where fields : Shape → List String
  | .field n t r => s!"{n}: {shape t}" :: fields r
  | _ => []

def sameFn (f g : FnDef) : Bool := reprStr f == reprStr g

/-- The order in which they can be deployed: each after those that it uses. -/
def inOrder (w : World) : World := Id.run do
  let mut out : World := []
  let mut left := w
  for _ in w do
    let ready := left.filter fun c => (below w c.id).all fun p => p = c.id || out.any (·.id = p) || !w.any (·.id = p)
    let ready := if ready.isEmpty then left else ready
    out := out ++ ready
    left := left.filter fun c => !ready.any (·.id = c.id)
  return out

structure File where
  path : String
  id : Principal
  version : Nat

/-- Those that follow from the others, or from what always holds: the storage has its types, and balances add up to at most the supply. -/
def derived (w : World) (qs : List Property) : List Property := Id.run do
  let under := w.map fun c => (c.id, below w c.id)
  let mut known := qs.filterMap (about w)
  let mut out : List Property := []
  for q in qs do
    let rest := known.filter (·.q.name ≠ q.name)
    let r := ((holds { w, known := rest, under } (w.map (·.id)) q {} [[]]).run { fuel := budget }).1
    if r.isNone then
      out := out ++ [q]
      known := rest
  return out

/-- The names of the theorems, each with its property. Those that follow from the others come last. -/
def theorems (w : World) (all : List Property) : List (Property × String) × List (Property × String) :=
  let follow := derived w all
  let number (letter : String) (l : List Property) := (l.zipIdx 1).map fun (q, i) => (q, s!"{letter}{i}")
  (number "P" (all.filter fun q => !follow.any (·.name = q.name)), number "D" follow)

/-- Does Lean's output say that this theorem holds, from no more than Lean's own three axioms? A gap in a proof would show up as `sorryAx`. -/
def accepts (output thm : String) : Bool :=
  let own := ["propext", "Classical.choice", "Quot.sound"]
  -- a long list goes over several lines
  match output.splitOn s!"'{thm}.holds' depends on axioms: [" with
  | [before, after] => (before.isEmpty || before.endsWith "\n") && ((((after.splitOn "]").headD "").splitOn ",").all fun a => own.contains a.trimAscii.toString)
  | _ => (output.splitOn "\n").contains s!"'{thm}.holds' does not depend on any axioms"

/-- The theorems that Lean's output finds fault with. Without them, the others may still hold. -/
def faults (proof output : String) : List String := Id.run do
  let lines := proof.splitOn "\n" |>.toArray
  let mut out : List String := []
  for l in output.splitOn "\n" do
    let [_, said] := l.splitOn ": error" | continue
    match said.splitOn "not shown: " with
    | [_, thm] => out := out ++ [thm.trimAscii.toString]
    | _ =>
      -- `file:line:column`
      let some n := ((l.splitOn ": error").headD "").splitOn ":" |>.reverse |>.drop 1 |>.head? |>.bind (·.toNat?) | continue
      let before := (lines.extract 0 n).toList.reverse
      let some at_ := before.find? fun l => l.startsWith "theorem " || l.startsWith "clarity_formula " | continue
      let name := ((at_.splitOn " ").getD 1 "")
      out := out ++ [(name.splitOn ".").headD ""]
  return (out.filter fun t => (t.startsWith "P" || t.startsWith "D") && (t.drop 1).toString.toNat?.isSome).eraseDups

/-- The proof for these properties, which are taken together: each may rely on the others. -/
def written (w : World) (files : List File) (all : List Property) : String := Id.run do
  let (qs, follow) := theorems w all
  let (ps, ds) := (qs.map (·.2), follow.map (·.2))
  let (qs, follow) := (qs.map (·.1), follow.map (·.1))
  let cells := (qs.flatMap fun q => ((about w q).map (·.cells)).getD []).eraseDups
  -- it only matters who acts if a formula says something of these contracts' own balances, so mostly there is no need
  let inside := if cells.any fun | .ft .. | .stx | .nft .. => true | _ => false then inside w else []
  let act := if inside.isEmpty then "true" else "false"
  let still := quiet w cells inside.isEmpty
  let loud : List Fn := w.flatMap fun c => c.fns.filterMap fun (n, f) => if f.kind = .pub && !still.contains (c.id, n) then some (c.id, n) else none
  let cs := (List.range files.length).map (s!"C{· + 1}")
  let ps' := list ps
  let mut out := ["import Clarity.Auto", "",
    "/-!", "Written by `clarity prove --proof`. For each property, the last theorems say: in every state that the chain can get to, from the deployment",
    "of the contracts in `world` on, and whatever the other contracts `o` are, a call of the property returns `true`, for all arguments of its types.", "-/", "open Clarity", "set_option maxHeartbeats 4000000", "set_option maxRecDepth 100000", "set_option linter.unusedSimpArgs false", "set_option linter.unusedSectionVars false", ""]
  for (f, c) in files.zip cs do out := out ++ [s!"clarity_contract {c} from {text f.path} at {text f.id.text} version {f.version}"]
  out := out ++ [s!"clarity_world world := {list cs}", ""]
  for (q, p) in qs.zip ps ++ follow.zip ds do out := out ++ [s!"clarity_formula {p} := world {text q.self.text} {text q.called}"]
  out := out ++ ["-- otherwise Lean counts a number like 10000000000000000 down, one by one", "section", "set_option allowUnsafeReducibility true",
    "attribute [local irreducible] Nat.decLe Nat.ble Nat.decEq Nat.beq Nat.decLt", ""]
  out := out ++ [s!"def I (s : State) : Prop := {if qs.isEmpty then "s = s" else " ∧ ".intercalate (ps.map (s!"{·} s"))}", "",
    s!"def cells : List Cell := {list (cells.map cell)}",
    s!"def inside : List Principal := {list (inside.map name)}",
    s!"def quiet : List Fn := {list (still.map fn)}",
    s!"def loud : List Fn := {list (loud.map fn)}", "",
    s!"theorem about : About world cells I := {if qs.isEmpty then "⟨by decide +kernel, fun _ _ _ _ => rfl⟩" else s!"by clar_about I {ps'}"}",
    s!"theorem later : ∀ s t, world.Typed s → Later s t → I s → I t := {if qs.isEmpty then "fun _ _ _ _ _ => rfl" else s!"by clar_later I {ps'}"}",
    s!"theorem deployed (o : World) : ∀ d s, Blank world s → (World.deployAll (world ++ o) d world s).Then I := by",
    if qs.isEmpty then "  intro d s _; cases World.deployAll (world ++ o) d world s <;> first | rfl | trivial" else s!"  clar_deployed I {ps'} world", "",
    "section", "variable (o : World) (D : Nat) (keep : CallsKeep (· ∉ inside) (Holds world I) (callN (world ++ o) D)) (ctx : Ctx) (args : List Value) (s : State)",
    "  (who : ctx.sender ∉ inside) (hs : Holds world I s)", "include keep who hs"]
  for (f, i) in loud.zip (List.range loud.length) do
    out := out ++ [s!"theorem step{i + 1} : (openCall (world ++ o) (within (world ++ o) world.ids (callN (world ++ o) D) 12) true ctx ({name f.1}) {text f.2} args s).Then (Holds world I) := by",
      "  have typed := hs.typed; have holds := hs.holds; have acts := who; simp only [inside, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true] at acts", "  clar_keep", s!"  clar_leaves I {ps'}"]
  out := out ++ ["end", "",
    "theorem steps : Steps world 12 (· ∉ inside) I quiet := by",
    "  refine .of loud (by decide +kernel) fun o D keep f hf ctx args s who hs => ?_",
    "  simp only [loud, List.mem_cons, List.not_mem_nil, or_false] at hf"].take (if loud.isEmpty then 4 else 5)
  if loud.isEmpty then out := out ++ ["  cases hf"]
  unless loud.isEmpty do
    out := out ++ [s!"  rcases hf with {" | ".intercalate (loud.map fun _ => "rfl")}"] ++
      (List.range loud.length).map fun i => s!"  · exact step{i + 1} o D keep ctx args s who hs"
  out := out ++ ["", "/-- The properties hold in every state that the chain can get to, whatever the other contracts `o` are. -/",
    "theorem always {o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) {s : State} (h : Reached world o s) : Holds world I s ∧ Balanced s :=",
    s!"  Reached.always about (fun _ h h' => h (List.all_eq_true.1 (by decide +kernel : inside.all (fun p => decide (p ∈ world.ids)) = true) _ h' |> of_decide_eq_true)) {if inside.isEmpty then "(fun _ _ h => by cases h)" else "(fun h => by cases h)"} (by decide +kernel : allQuiet world cells {act} quiet = true) steps later (by decide +kernel) others (deployed o) h"]
  out := out ++ ["end"]
  for d in ds do out := out ++ ["", s!"theorem {d}.follows : ∀ s, world.Typed s → Balanced s → I s → {d} s := by clar_derived I {d} {ps'}"]
  for (q, p) in qs.zip ps ++ follow.zip ds do
    out := out ++ ["", s!"theorem {p}.holds \{o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) \{s : State} (h : Reached world o s) (d : Nat) (ctx : Ctx) \{args : List Value}",
      s!"    (count : args.length = {q.fn.params.length}) (types : takes {reprStr q.fn.types} args = true) :",
      s!"    callN (world ++ o) (d + 13) true ctx ({name q.self}) {text q.called} args s = .ok (.bool true) s := by",
      if ds.contains p then s!"  have ⟨this, balanced⟩ := always others h; have h{p} := {p}.follows s this.typed balanced this.holds"
      else s!"  have := (always others h).1; have {if ps.length = 1 then "hP1" else s!"⟨{", ".intercalate (ps.map ("h" ++ ·))}⟩"} := this.holds",
      s!"  exact ({p}.says _ _ this.typed d h{p}).call (find_append rfl) rfl ctx count.symm types"]
  out := out ++ [""] ++ (ps ++ ds).map (s!"#print axioms {·}.holds")
  return "\n".intercalate out ++ "\n"

end Clarity.Write
