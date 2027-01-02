import Clarity.Helpers
import Clarity.Auto

/-!
# Writing a proof

`written` is a Lean file that proves properties of a project, for `clarity prove --proof`. Whether they are proved is for Lean to say: this
only writes down which functions there are and what they write. `accepts` reads Lean's answer.
-/
namespace Clarity.Write
open Clarity.Prove Clarity.Explore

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

def sameFn (f g : FnDef) : Bool := reprStr f == reprStr g

structure File where
  path : String
  id : Principal
  version : Nat

/-- Those that follow from the others, or from what always holds: the storage has its types, and balances add up to at most the supply. -/
def derived (w : World) (qs : List Property) : List Property := Id.run do
  let under := w.map fun c => (c.id, below w c.id)
  let mut known := qs.filterMap (about w)
  let laws := (qs.flatMap (·.sums)).foldl (fun l s => if l.any fun k => k.q.sums.any fun r => r.self = s.self && r.name = s.name then l else l ++ lawsOf w s) []
  let mut out : List Property := []
  for q in qs do
    let rest := known.filter (·.q.name ≠ q.name)
    let r := ((holds { w, known := rest ++ laws, under } (w.map (·.id)) q {} [[]]).run { fuel := budget }).1
    if r.isNone then
      out := out ++ [q]
      known := rest
  return out

/-- The names of the theorems, each with its property. Those that follow from the others come last. -/
def theorems (w : World) (all : List Property) : List (Property × String) × List (Property × String) × List (Property × String) :=
  let (tests, all) := all.partition (·.isTest)
  let follow := derived w all
  let number (letter : String) (l : List Property) := (l.zipIdx 1).map fun (q, i) => (q, s!"{letter}{i}")
  (number "P" (all.filter fun q => !follow.any (·.name = q.name)), number "D" follow, number "T" tests)

/-- The sums that these use, each once, with a name. -/
def sums (qs : List Property) : List (Sum × String) :=
  let all := (qs.flatMap (·.sums)).foldl (fun l s => if l.any fun r => r.self = s.self && r.name = s.name then l else l ++ [s]) []
  (all.zipIdx 1).map fun (s, i) => (s, s!"S{i}")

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
      let some at_ := before.find? fun l => l.startsWith "theorem " || l.startsWith "clarity_formula " || l.startsWith "clarity_sum " || l.startsWith "def " | continue
      let name := ((at_.splitOn " ").getD 1 "")
      out := out ++ [(name.splitOn ".").headD ""]
  let names := out.map fun t => (t.splitOn ".").headD ""
  -- without a sum, the properties that use it can't be stated
  let uses := lines.toList.filterMap fun l =>
    let words := (l.replace "," "").splitOn " "
    if l.startsWith "clarity_formula " && words.any (fun t => t.startsWith "S" && names.contains t) then words[1]? else none
  return ((names ++ uses).filter fun t => (t.startsWith "P" || t.startsWith "D" || t.startsWith "T") && (t.drop 1).toString.toNat?.isSome).eraseDups

/-- Tells a file that may be replaced from one that somebody else wrote. -/
def mark : String := "Written by `clarity prove --proof`"

/-- The proof that the test `t` passes, in every state in which the properties `ps` hold, and its last theorem. -/
def test (w : World) (inside : Bool) (ps : List String) (q : Property) (t : String) : List String × List String := Id.run do
  let me := name q.self
  let types := reprStr q.fn.types
  let given := s!"\{o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) \{s : State} (h : Reached world o s) (D : Nat) \{sender caller : Principal}\n    (outsiders : sender ∉ world.ids ∧ caller ∉ world.ids) \{args : List Value} (types : takes {types} args = true)"
  let start := "openCall (world ++ o) (within (world ++ o) world.ids (callN (world ++ o) D) 12) true"
  let acts := "simp only [inside, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true] at acts"
  if asks q.fn.body = 0 then return (["",
    s!"theorem {t}.run (o : World) (D : Nat) (keep : CallsKeep (· ∉ inside) (Holds world I) (callN (world ++ o) D)) (sender caller : Principal) (args : List Value) (s : State)",
    s!"    (who : sender ∉ inside) (outsiders : sender ∉ world.ids ∧ caller ∉ world.ids) (balanced : Balanced s) (hs : Holds world I s) (types : takes {types} args = true) :",
    s!"    ((openCall (world ++ o) (testing (world ++ o) world.ids (within (world ++ o) world.ids (callN (world ++ o) D) 12) noCall (D + 12)) false ⟨sender, caller, {me}⟩ ({me}) {text q.called} args s).tried).Then fun _ => False := by",
    s!"  have typed := hs.typed; have holds := hs.holds; have acts := who; {acts}", "  clar_keep", s!"  all_goals clar_test I {list ps}"], ["",
    s!"theorem {t}.holds {given} :", s!"    (runTest (world ++ o) world.ids D noCall sender caller ({me}) {text q.called} args s).Passes :=",
    s!"  have ⟨now, balanced⟩ := always others h",
    s!"  runTest_passes (n := 12) (m := 12) ({t}.run o D (keeps o D) sender caller args s (outside _ outsiders.1) outsiders balanced now types)"])
  let bodies := (reached w everyCall [(q.self, q.called)] []).filterMap fun (p, f) => (w.find p f).map fun fd => (p, fd)
  let cells := (bodies.flatMap fun (p, fd) => touches p fd.body).eraseDups
  let pubs : List Fn := w.flatMap fun c => c.fns.filterMap fun (n, f) => if f.kind = .pub then some (c.id, n) else none
  let silent := (pubs.map fun f => (f, loopCells w f.1 f.2)).filter fun (f, cs) => cells.all (!cs.contains ·) && changesOnly w f.1 f.2 cs
  let loud := pubs.filter fun f => !silent.any (·.1 = f)
  -- what runs in a contract that isn't here may call again, and then `t` has to be kept from one call to the next
  let far := loud.any fun f => (reached w everyCall [f] []).any fun (p, g) => (w.find p g).any fun fd => callsTrait fd.body || (fd.body.calls w p).any fun (r, h) => (w.find r h).isNone
  let still := quiet w cells !inside
  let loud := if far then pubs.filter (!still.contains ·) else loud
  let mut out := ["", s!"def {t}.cells : List Cell := {list (cells.map cell)}", s!"def {t}.loud : List Fn := {list (loud.map fn)}",
    if far then s!"def {t}.quiet : List Fn := {list (still.map fn)}" else s!"def {t}.silent : List (Fn × List Cell) := {list (silent.map fun (f, cs) => s!"({fn f}, {list (cs.map cell)})")}",
    s!"theorem {t}.about (sender caller : Principal) (s : State) : About world {t}.cells ({t} sender caller s) := by clar_about {t} []",
    s!"theorem {t}.start : ∀ sender caller s, world.Typed s → I s → {t} sender caller s s := by", s!"  intro sender caller s typed holds; clar_same {t} {list ("I" :: ps)}"]
  for (f, i) in loud.zip (List.range loud.length) do
    out := out ++ if far then
      [s!"theorem {t}.step{i + 1} (sender caller : Principal) (s₀ : State) (o : World) (D : Nat) (keep : CallsKeep (· ∉ inside) (Holds world ({t} sender caller s₀)) (callN (world ++ o) D)) (ctx : Ctx) (args : List Value) (s : State)",
        s!"    (who : ctx.sender ∉ inside) (hs : Holds world ({t} sender caller s₀) s) : ({start} ctx ({name f.1}) {text f.2} args s).Then (Holds world ({t} sender caller s₀)) := by",
        s!"  have typed := hs.typed; have holds := hs.holds; have acts := who; {acts}", "  clar_keep", s!"  clar_leaves {t} []"]
    else
      [s!"theorem {t}.step{i + 1} (o : World) (D : Nat) (sender caller : Principal) (args : List Value) (s : State) (who : sender ∉ inside) (outsiders : sender ∉ world.ids ∧ caller ∉ world.ids) (balanced : Balanced s)",
        s!"    (now : Holds world I s) (hs : Holds world ({t} sender caller s) s) : ({start} ⟨sender, caller, caller⟩ ({name f.1}) {text f.2} args s).Then (Holds world ({t} sender caller s)) := by",
        s!"  have typed := hs.typed; have holds := hs.holds; have known := now.holds; have acts := who; {acts}; try simp only {list ("I" :: ps)} at known", "  clar_keep", s!"  clar_leaves {t} []"]
  let each (given : String) := if loud.isEmpty then ["    cases hf"] else
    [s!"    simp only [{t}.loud, List.mem_cons, List.not_mem_nil, or_false] at hf", s!"    rcases hf with {" | ".intercalate (loud.map fun _ => "rfl")}"] ++ (List.range loud.length).map fun i => s!"    · exact {t}.step{i + 1} {given}"
  let mut last := ["", s!"theorem {t}.holds {given}", s!"    \{p : Principal} (ours : p ∈ world.ids) (f : String) (given : List Value) :",
    s!"    (runTest (world ++ o) world.ids D (anyCall (world ++ o) D p f given) sender caller ({me}) {text q.called} args s).Passes := by",
    "  have ⟨now, balanced⟩ := always others h; have who := outside _ outsiders.1",
    s!"  have start : Holds world ({t} sender caller s) s := ⟨now.typed, {t}.start sender caller s now.typed now.holds⟩"]
  last := last ++ if far then
      [s!"  have steps : Steps world 12 (· ∉ inside) ({t} sender caller s) {t}.quiet := by", s!"    refine .of {t}.loud (by decide +kernel) fun o D keep f hf ctx args s' who hs => ?_"] ++ each "sender caller s o D keep ctx args s' who hs" ++
      [s!"  have after := callN_always ({t}.about sender caller s) outside inner (by decide +kernel) steps o D true ⟨sender, caller, caller⟩ p f given s (.inl rfl) who start"]
    else
      [s!"  have after := callN_once ({t}.about sender caller s) {t}.silent {t}.loud (by decide +kernel) (by decide +kernel) (ctx := ⟨sender, caller, caller⟩) (depth := 12) (o := o) (D := D) (fun f hf args => by"] ++ each "o D sender caller args s who outsiders balanced now start" ++
      ["    ) start ours f given ((keeps o D ⟨sender, caller, caller⟩ p f given s who now).imp fun _ h => h.typed)"]
  return (out, last ++ [s!"  exact Relates.passes (find_append rfl) (fun t ht => {t}.says o sender caller s t now.typed ht.typed D ht.holds) start after types"])

/-- The proof for these properties, which are taken together: each may rely on the others. -/
def written (w : World) (files : List File) (all : List Property) : String := Id.run do
  let (qs, follow, tests) := theorems w all
  let (ps, ds) := (qs.map (·.2), follow.map (·.2))
  let (qs, follow) := (qs.map (·.1), follow.map (·.1))
  let sums := sums (qs ++ follow)
  let used (q : Property) : List (Sum × String) := sums.filter fun (s, _) => q.sums.any fun r => r.self = s.self && r.name = s.name
  -- what is shown of every state: the properties, and that what is added up is finite
  let parts := ps ++ sums.map (s!"{·.2}.finite")
  let cells := ((qs.flatMap fun q => ((about w q).map (·.cells)).getD []) ++ sums.flatMap (·.1.keys.map (·.1))).eraseDups
  -- it only matters who acts if a formula says something of these contracts' own balances, so mostly there is no need
  let inside := if cells.any fun | .ft .. | .nft .. => true | _ => false then inside w else []
  let act := if inside.isEmpty then "true" else "false"
  let anys := tests.filter fun (q, _) => 0 < asks q.fn.body
  let still := quiet w cells inside.isEmpty
  let loud : List Fn := w.flatMap fun c => c.fns.filterMap fun (n, f) => if f.kind = .pub && !still.contains (c.id, n) then some (c.id, n) else none
  let cs := (List.range files.length).map (s!"C{· + 1}")
  let ps' := list parts
  let mut out := ["import Clarity.Auto", "",
    "/-!", s!"{mark}. For each property, the last theorems say: in every state that the chain can get to, from the deployment",
    "of the contracts in `world` on, in this order and with nothing in between, and whatever the other contracts `o` are, a call of the property returns `true`, for all arguments of its types.",
    "A test passes, as `Clarity/Test.lean` defines it, also with any call of these contracts as `any-call`."] ++ (if sums.isEmpty then [] else
    ["If a property uses a `sum-of-` function, this is so where that function returns `n`, the sum of what the function for one entry returns (`SumOf` in `Clarity/Sums.lean`)."]) ++ ["-/", "open Clarity", "set_option maxHeartbeats 1000000", "set_option maxRecDepth 100000", "set_option linter.unusedSimpArgs false", "set_option linter.unusedSectionVars false", ""]
  for (f, c) in files.zip cs do out := out ++ [s!"clarity_contract {c} from {text f.path} at {text f.id.text} version {f.version}"]
  out := out ++ [s!"clarity_world world := {list cs}", ""]
  for (s, n) in sums do out := out ++ [s!"clarity_sum {n} := world {text s.self.text} {text s.called}"]
  for (q, p) in qs.zip ps ++ follow.zip ds ++ anys do
    let uses := (used q).map fun (s, n) => s!"{text s.self.text} {text s.name} {n}"
    out := out ++ [s!"clarity_formula {p} := world {text q.self.text} {text q.called}{if uses.isEmpty then "" else s!" with {", ".intercalate uses}"}"]
  out := out ++ ["-- otherwise Lean counts a number like 10000000000000000 down, one by one", "section", "set_option allowUnsafeReducibility true",
    "attribute [local irreducible] Nat.decLe Nat.ble Nat.decEq Nat.beq Nat.decLt", ""]
  out := out ++ [s!"def I (s : State) : Prop := {if parts.isEmpty then "s = s" else " ∧ ".intercalate (parts.map (s!"{·} s"))}", "",
    s!"def cells : List Cell := {list (cells.map cell)}",
    s!"def inside : List Principal := {list (inside.map name)}",
    s!"def quiet : List Fn := {list (still.map fn)}",
    s!"def loud : List Fn := {list (loud.map fn)}", "",
    s!"theorem about : About world cells I := {if parts.isEmpty then "⟨by decide +kernel, fun _ _ _ _ => rfl⟩" else s!"by clar_about I {ps'}"}",
    s!"theorem later : ∀ s t, world.Typed s → Later s t → I s → I t := {if parts.isEmpty then "fun _ _ _ _ _ => rfl" else s!"by clar_later I {ps'}"}",
    s!"theorem deployed (o : World) : ∀ d s, Blank world s → (World.deployAll (world ++ o) d world s).Then I := by",
    if parts.isEmpty then "  intro d s _; cases World.deployAll (world ++ o) d world s <;> first | rfl | trivial" else s!"  clar_deployed I {ps'} world", "",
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
  out := out ++ ["", "theorem outside (p : Principal) (h : p ∉ world.ids) : p ∉ inside := fun h' => h (List.all_eq_true.1 (by decide +kernel : inside.all (fun p => decide (p ∈ world.ids)) = true) _ h' |> of_decide_eq_true)",
    s!"theorem inner : {act} = true → ∀ p : Principal, p ∉ inside := {if inside.isEmpty then "fun _ _ h => by cases h" else "fun h => by cases h"}",
    "theorem still : allQuiet world cells " ++ act ++ " quiet = true := by decide +kernel", "",
    "/-- The properties hold in every state that the chain can get to, whatever the other contracts `o` are. -/",
    "theorem always {o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) {s : State} (h : Reached world o s) : Holds world I s ∧ Balanced s :=",
    "  Reached.always about outside inner still steps later (by decide +kernel) others (deployed o) h"]
  unless tests.isEmpty do
    out := out ++ ["theorem keeps (o : World) (D : Nat) : CallsKeep (· ∉ inside) (Holds world I) (callN (world ++ o) D) :=",
      "  fun ctx p f args s who hs => callN_always about outside inner still steps o D true ctx p f args s (.inl rfl) who hs"]
  let shown := tests.map fun (q, t) => test w (!inside.isEmpty) ps q t
  out := out ++ shown.flatMap (·.1)
  out := out ++ ["end"]
  for d in ds do out := out ++ ["", s!"theorem {d}.follows : ∀ s, world.Typed s → Balanced s → I s → {d} s := by clar_derived I {d} {ps'}"]
  for (q, p) in qs.zip ps ++ follow.zip ds do
    let all := if parts.isEmpty then "_" else if parts.length = 1 then s!"h{parts.headD ""}" else s!"⟨{", ".intercalate (parts.map ("h" ++ ·))}⟩"
    let all := all.replace "." "_"
    let mine := (used q).zipIdx 1
    let call (w : String) := s!"callN ({w} ++ o) (d + 13) true ctx ({name q.self}) {text q.called} args s = .ok (.bool true) s"
    let adds := mine.map fun ((s, _), i) => s!"(SumOf world ({name s.self}) {text s.called} {reprStr s.fn.types} s n{i} ∧ n{i} ≤ maxUint) ∧ "
    let saying := s!"world.saying {list (mine.map fun ((s, _), i) => s!"(({name s.self}, {text s.name}), n{i})")}"
    out := out ++ ["", s!"theorem {p}.holds \{o : World} (others : ∀ c ∈ o, c.id ∉ world.ids) \{s : State} (h : Reached world o s) (d : Nat) (ctx : Ctx) \{args : List Value}",
      s!"    (count : args.length = {q.fn.params.length}) (types : takes {reprStr q.fn.types} args = true) :",
      if mine.isEmpty then s!"    {call "world"} := by"
      else s!"    ∃ {" ".intercalate (mine.map (s!"n{·.2}"))}, {String.join adds}\n      {call saying} := by",
      if ds.contains p then s!"  have ⟨this, balanced⟩ := always others h; have h{p} := {p}.follows s this.typed balanced this.holds; have {all} := this.holds"
      else s!"  have := (always others h).1; have {all} := this.holds"] ++
      if mine.isEmpty then [s!"  exact ({p}.says _ _ this.typed d h{p}).call (find_append rfl) rfl ctx count.symm types"] else
      [s!"  have ⟨{", ".intercalate (mine.map (s!"fits{·.2}"))}, says⟩ := {p}.says o s this.typed d h{p}",
        s!"  exact ⟨{", ".intercalate (mine.map fun ((_, n), _) => s!"{n} s")}, {", ".intercalate (mine.map fun ((_, n), i) => s!"⟨{n}.adds s this.typed h{n}_finite, fits{i}⟩")}, says.call (find_append rfl) rfl ctx count.symm types⟩"]
  out := out ++ shown.flatMap (·.2) ++ [""] ++ (ps ++ ds ++ tests.map (·.2)).map (s!"#print axioms {·}.holds")
  return "\n".intercalate out ++ "\n"

end Clarity.Write
