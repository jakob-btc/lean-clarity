import Clarity.Prove
import Clarity.Parse

/-!
# Stand-ins for contracts that users bring

A function that takes a contract, such as a token, can't be called if the project has none that fits. So the search for calls that break a
property adds a simple one for the traits that public functions and tests take. Anybody could deploy it.
-/
namespace Clarity.Prove
open Clarity

/-- The type in Clarity. -/
partial def typeText : Shape → String
  | .uint => "uint" | .int => "int" | .bool => "bool" | .principal => "principal" | .trait _ => "principal"
  | .buff n => s!"(buff {n})" | .ascii n => s!"(string-ascii {n})" | .utf8 n => s!"(string-utf8 {n})"
  | .opt t => s!"(optional {typeText t})" | .resp t u => s!"(response {typeText t} {typeText u})" | .list n t => s!"(list {n} {typeText t})"
  | .nil => "" | .field n t r => "{ " ++ ", ".intercalate (fields (.field n t r)) ++ " }"
where fields : Shape → List String
  | .field n t r => s!"{n}: {typeText t}" :: fields r
  | _ => []

/-- Some value of the type, in Clarity. -/
partial def plain : Shape → String
  | .uint => "u0" | .int => "0" | .bool => "true" | .principal | .trait _ => "tx-sender"
  | .buff _ => "0x" | .ascii _ => "\"\"" | .utf8 _ => "u\"\"" | .opt _ => "none" | .resp t _ => s!"(ok {plain t})" | .list .. => "(list)"
  | .nil => "" | .field n t r => "{ " ++ ", ".intercalate (fields (.field n t r)) ++ " }"
where fields : Shape → List String
  | .field n t r => s!"{n}: {plain t}" :: fields r
  | _ => []

partial def traitsIn : Shape → List TraitId
  | .trait t => [t]
  | .opt t | .list _ t => traitsIn t
  | .resp a b | .field _ a b => traitsIn a ++ traitsIn b
  | _ => []

abbrev Sig := String × List Shape × Shape

structure StandIn where
  contract : Contract
  source : String

/-- One contract with these functions: a token whose balances are kept, and that gives anybody as many as they ask for. What isn't known by its
name succeeds and does nothing. -/
def standIn (id : Principal) (decimals : Nat) (sigs : List Sig) : Option StandIn := do
  let has n := (sigs.lookup n).isSome
  let nft := has "get-owner"
  let token := has "get-balance" || has "transfer"
  let one : Sig → String := fun (n, args, result) =>
    let ps := (List.range args.length).map fun i => s!"a{i}"
    let head := s!"(define-public ({" ".intercalate (n :: (ps.zip args).map fun (p, t) => s!"({p} {typeText t})")}) "
    let body := match n, args, result with
      | "transfer", .uint :: .principal :: .principal :: _, .resp .bool .uint =>
        s!"(begin (asserts! (is-eq tx-sender a1) (err u4)) ({if nft then "nft" else "ft"}-transfer? {if nft then "item a0" else "coin a0"} a1 a2))"
      | "get-balance", [.principal], .resp .uint _ => "(ok (ft-get-balance coin a0))"
      | "get-total-supply", [], .resp .uint _ => "(ok (ft-get-supply coin))"
      | "get-decimals", [], .resp .uint _ => s!"(ok u{decimals})"
      | "get-owner", [.uint], .resp (.opt .principal) _ => "(ok (nft-get-owner? item a0))"
      | "mint", [.uint, .principal], .resp .bool .uint => "(ft-mint? coin a0 a1)"
      | "burn", [.uint, .principal], .resp .bool .uint => "(begin (asserts! (is-eq tx-sender a1) (err u4)) (ft-burn? coin a0 a1))"
      | _, _, r => plain r
    s!"{head}{body})"
  let more := if !token then [] else if nft then ["(define-public (get-some (id uint)) (nft-mint? item id tx-sender))"] else ["(define-public (get-some (amount uint)) (ft-mint? coin amount tx-sender))"]
  let source := "\n".intercalate (["(define-fungible-token coin)", "(define-non-fungible-token item uint)"] ++ sigs.map one ++ more)
  let .ok contract := Parse.contract id 3 source | none
  return { contract, source }

/-- Those that this project could use. One serves as many traits as it can, and of a token there are two, with 6 and with 18 decimals. -/
def standIns (w : World) (who : Principal) : List StandIn := Id.run do
  -- an address of the same network, as `is-standard` asks for: 22 is mainnet's
  let main := w.any fun c => principalCode c.id / 2 ^ 160 ∈ [20, 22]
  let at_ : Principal := if main then .standard (22 * 2 ^ 160 + principalCode who % 2 ^ 160) else who
  let ts := (w.flatMap fun c => c.fns.flatMap fun (n, f) => if f.kind = .pub || n.startsWith "test-" then f.types.flatMap traitsIn else []).eraseDups
  let mut groups : List (List Sig) := []
  for (p, n) in ts do
    let some sigs := (w.contract p).bind (·.decls.traits.lookup n) | continue
    -- it can't make up a contract to return
    if sigs.isEmpty || sigs.any fun (_, _, r) => !(r matches .resp ..) then continue
    let agrees (g : List Sig) : Bool := sigs.all fun (f, sig) => (g.lookup f).all (· == sig)
    match groups.findIdx? agrees with
    | some i => groups := groups.modify i fun g => g ++ sigs.filter fun (f, _) => (g.lookup f).isNone
    | none => groups := groups ++ [sigs]
  let mut out : List StandIn := []
  for (g, i) in groups.zipIdx do
    for d in if (g.lookup "get-balance").isSome then [6, 18] else [6] do
      if let some s := standIn (.contract (principalCode at_) s!"stand-in-{i + 1}{if d = 18 then "b" else ""}") d g then out := out ++ [s]
  return out

end Clarity.Prove
