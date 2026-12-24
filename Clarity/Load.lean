import Clarity.Parse
import Clarity.Attr

/-!
# Loading contracts into Lean

`clarity_contract C from "path" at "SP….name" version 4` parses a source file while Lean compiles, and defines
`C.contract` and one definition per function, such as `C.«log-reward»`.

`clarity_world w := [C, D]` defines the world of those contracts, and proves one lookup lemma per
function, tagged `clar_find` for the simplifier. It also checks how the contracts use each other (`Clarity.Check`).
-/
namespace Clarity.Load
open Lean Elab Command Meta

def addDef (n : Name) (type value : Lean.Expr) : CommandElabM Unit := liftCoreM do
  addAndCompile <| .defnDecl {
    name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  enableRealizationsForConst n

unsafe def evalContract (n : Name) : CommandElabM Contract := liftCoreM <| evalConst Contract n

/-- Load a contract, with the version of Clarity it was deployed as. The file must be in this project, in a folder that the
`lakefile` lists as an `input_dir`: Lake rebuilds the proofs only when a file there changes. -/
elab "clarity_contract " c:ident " from " path:str " at " id:str &" version " v:num : command => do
  if path.getString.startsWith "/" || (path.getString.splitOn "/").contains ".." then
    throwErrorAt path "the contract must be inside the project; if it changed elsewhere, proofs about it would not be rebuilt"
  let src ← IO.FS.readFile path.getString
  let parsed : Except String Contract := do match ← Parse.contractId id.getString with
    | .standard _ => throw "expected a contract's address, SP….name"
    | p => Parse.contract p v.getNat src
  match parsed with
  | .error e => throwError "{path.getString}: {e}"
  | .ok k =>
    let base := (← getCurrNamespace) ++ c.getId
    let mut fns : List Lean.Expr := []
    for (n, f) in k.fns do
      let d := base ++ Name.mkSimple n
      addDef d (mkConst ``FnDef) (toExpr f)
      fns := fns ++ [← liftTermElabM <| mkAppM ``Prod.mk #[toExpr n, mkConst d]]
    let fnTy ← liftTermElabM <| mkAppM ``Prod #[mkConst ``String, mkConst ``FnDef]
    let fnList ← liftTermElabM <| mkListLit fnTy fns
    addDef (base ++ `contract) (mkConst ``Contract)
      (mkApp4 (mkConst ``Contract.mk) (toExpr k.id) fnList (toExpr k.init) (toExpr k.decls))
    -- what the proofs will use must be what was parsed
    let loaded ← match (unsafe evalContract (base ++ `contract)) with | m => m
    unless reprStr loaded == reprStr k do throwError "{path.getString}: loaded contract differs from the parsed one"

elab "clarity_world " w:ident " := " "[" cs:ident,* "]" : command => do
  elabCommand (← `(def $w : World := [$[$(cs.getElems.map fun c => mkIdentFrom c (c.getId ++ `contract))],*]))
  let w' ← liftCoreM <| realizeGlobalConstNoOverload w
  let mut world : World := []
  for c in cs.getElems do
    let k ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom c (c.getId ++ `contract))
    let v ← match (unsafe evalContract k) with | m => m
    if world.any (·.id = v.id) then throwErrorAt c "two contracts of this world have the same address and name"
    world := world ++ [v]
  for (c, v) in cs.getElems.toList.zip world do
    if let .error e := v.check world then throwErrorAt c "{c.getId}: {e}"
  for c in cs.getElems do
    let k ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom c (c.getId ++ `contract))
    let base := k.getPrefix
    let v ← match (unsafe evalContract k) with | m => m
    let idThm := base ++ `id_eq
    -- another world may have the contract too
    unless (← getEnv).contains idThm do liftTermElabM do
      let lhs := mkApp (mkConst ``Contract.id) (mkConst k)
      addDecl <| .thmDecl { name := idThm, levelParams := [], type := ← mkEq lhs (toExpr v.id),
                            value := ← mkEqRefl lhs }
    elabCommand (← `(attribute [clar_find] $(mkIdent idThm)))
    for (f, _) in v.fns do
      let thm := w' ++ `find ++ c.getId ++ Name.mkSimple f
      liftTermElabM do
        let lhs := mkApp3 (mkConst ``World.find) (mkConst w') (toExpr v.id) (toExpr f)
        let rhs ← mkAppM ``Option.some #[mkConst (base ++ Name.mkSimple f)]
        let type ← mkEq lhs rhs
        addDecl <| .thmDecl { name := thm, levelParams := [], type, value := ← mkEqRefl rhs }
      elabCommand (← `(attribute [clar_find] $(mkIdent thm) $(mkIdent (base ++ Name.mkSimple f))))
  liftTermElabM do
    let type ← mkEq (mkApp (mkConst ``World.asDeclared) (mkConst w')) (mkConst ``true)
    addDecl <| .thmDecl { name := w' ++ `declared, levelParams := [], type, value := ← mkEqRefl (mkConst ``true) }

end Clarity.Load
