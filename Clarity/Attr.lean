import Lean

/-- `set_option trace.clarity.stuck true` says why the model has no answer, where a goal turns into `False`. -/
initialize Lean.registerTraceClass `clarity.stuck

/-- Function lookups and bodies of loaded contracts. -/
register_simp_attr clar_find
/-- Rules that run the interpreter symbolically. -/
register_simp_attr clar
/-- Specifications of functions already proved, used instead of running them again. -/
register_simp_attr clar_spec
/-- What a value of a declared type looks like. -/
register_simp_attr clar_typed

/-- For the proofs that `clarity prove` writes: how a run goes on, with what is read from storage in parts. -/
register_simp_attr clar_auto
/-- For the same: what storage holds after a write. -/
register_simp_attr clar_state
/-- For the same: small steps of logic. -/
register_simp_attr clar_logic

/-- Functions that `clar_step` leaves as calls, written `contract.function`, because a proof uses their
specification instead. -/
initialize clarStop : Lean.SimpleScopedEnvExtension String (List String) ←
  Lean.registerSimpleScopedEnvExtension { addEntry := fun l s => s :: l, initial := [] }

/-- `clar_stop "contract.function"`: do not open this function from here on. -/
elab "clar_stop " ns:str+ : command => do
  for n in ns do
    let f := (n.getString.splitOn ".").getLastD ""
    unless (← Lean.getEnv).constants.fold (fun found m _ => found || (match m with | .str _ s => s == f | _ => false)) false do
      Lean.throwErrorAt n "no loaded contract has a function {f}"
    clarStop.add n.getString
