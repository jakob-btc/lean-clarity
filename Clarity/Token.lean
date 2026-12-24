import Clarity.Depth
import Clarity.Effects
import Clarity.Typed

/-!
# What a standard token (SIP-010) must do

`Sip010 w T depth` says that contract `T.contract` is a correct standard token:

* if `transfer` succeeds, `T.may` allowed it, and it moved exactly the given amount from the sender to the recipient and changed nothing
  else in any contract. Otherwise it returns an error with a number, or aborts, and changes nothing;
* `get-balance` and `get-total-supply` report what `T` says they do, and the other read-only functions return values of their types,
  unless they abort.

It doesn't say that a transfer ever succeeds, as a token may refuse one for its own reasons. `Delivers` does. Neither says anything about
the token's other functions, such as who can mint.

Prove `Sip010` once for a token, then use `Sip010.transferred` for each call to it instead of running the token's code. `Examples/Bank.lean`
does this. A token doesn't fit if it takes a fee, writes to its own storage in a transfer, or isn't a
`define-fungible-token`. Whether a transfer prints its memo, as the standard asks, isn't checked.
-/
namespace Clarity

/-- What a reader has to know about a token. -/
structure Token where
  contract : Principal
  /-- Its name in `define-fungible-token`. -/
  name : String
  /-- Other tokens of the contract that count towards the balance and the supply, but can't be sent, such as sBTC's locked coins. -/
  locked : List String := []
  /-- Whose coins a call may send. The standard asks for the account that signed the transaction. Some tokens allow the caller too. -/
  may : Ctx → Principal → Prop := fun ctx src => ctx.sender = src
  /-- What storage has to hold for transfers and balances, such as `world.Typed` if one reads a blacklist. Nothing, for
  a simple token. -/
  needs : State → Prop := fun _ => True

/-- What `p` can send. -/
def Token.spendable (T : Token) (s : State) (p : Principal) : Nat := s.ft T.contract T.name p
def Token.balance (T : Token) (s : State) (p : Principal) : Nat := T.locked.foldl (fun n t => n + s.ft T.contract t p) (T.spendable s p)
def Token.supply (T : Token) (s : State) : Nat := T.locked.foldl (fun n t => n + s.supply T.contract t) (s.supply T.contract T.name)

/-- `a` of token `t` of contract `c` moved from `p` to `q`, and nothing else changed. -/
structure TokenMoved (c : Principal) (t : String) (s : State) (p q : Principal) (a : Nat) (s' : State) : Prop where
  positive : a ≠ 0
  distinct : p ≠ q
  enough : a ≤ s.ft c t p
  ft : ∀ c' t' r, s'.ft c' t' r = if c' = c ∧ t' = t ∧ r = q then s.ft c t q + a
    else if c' = c ∧ t' = t ∧ r = p then s.ft c t p - a else s.ft c' t' r
  only : ChangedOnly [.ft c t] s s'
  /-- It counts against an allowance once, and nothing else does. -/
  counted : s'.moved = (p, c, t, a) :: s.moved ∧ s'.nftMoved = s.nftMoved ∧ s'.stxMoved = s.stxMoved

namespace TokenMoved
variable {c : Principal} {t : String} {s s' : State} {p q : Principal} {a : Nat}

/-- What `ft-transfer?` leaves when it succeeds. -/
theorem of (h0 : a ≠ 0) (h1 : p ≠ q) (h2 : a ≤ s.ft c t p) :
    TokenMoved c t s p q a (((s.setFt c t p (s.ft c t p - a)).setFt c t q (s.ft c t q + a)).move p c t a) := by
  refine ⟨h0, h1, h2, fun c' t' r => rfl, ?_, rfl, rfl, rfl⟩
  exact ((ChangedOnly.setFt (by simp)).trans (.setFt (by simp))).move

/-- … and what a `print` after it leaves. -/
theorem log (h : TokenMoved c t s p q a s') (v : Value) : TokenMoved c t s p q a (s'.log v) :=
  ⟨h.positive, h.distinct, h.enough, h.ft, h.only.log, h.counted⟩

/-- … and what an `as-contract?` around it leaves. -/
theorem inScope (h : TokenMoved c t s.clearMoved p q a s') : TokenMoved c t s p q a (s'.addMoved s) :=
  ⟨h.positive, h.distinct, h.enough, h.ft, ChangedOnly.addMoved { h.only with },
    by simp [State.addMoved, h.counted, State.clearMoved]⟩

variable (h : TokenMoved c t s p q a s')
include h
theorem var : s'.var = s.var := by funext c n; exact h.only.var c n (by simp)
theorem map : s'.map = s.map := by funext c n; exact h.only.map c n (by simp)
theorem supply : s'.supply = s.supply := by funext c n; exact h.only.supply c n (by simp)
theorem nft : s'.nft = s.nft := by funext c n; exact h.only.nft c n (by simp)
theorem stx : s'.stx = s.stx := h.only.stx (by simp)
theorem time : s'.time = s.time := h.only.block.1
/-- The token's balances afterwards. -/
theorem at' (r : Principal) : s'.ft c t r = if r = q then s.ft c t q + a else if r = p then s.ft c t p - a else s.ft c t r := by
  rw [h.ft]; simp
/-- Nobody else's balance goes down. -/
theorem kept {r : Principal} (hr : r ≠ p) : s.ft c t r ≤ s'.ft c t r := by
  rw [h.at', ite_eq_right hr]
  split
  · subst_vars; exact Nat.le_add_right _ _
  · exact Nat.le_refl _
end TokenMoved

/-- The arguments of `transfer`. -/
def transferArgs (a : Nat) (src dst : Principal) (memo : Option Value) : List Value :=
  [.uint a, .principal src, .principal dst, memo.elim .none .some]

/-- The standard's read-only functions without arguments, and what each returns. -/
def sip010Info : List (String × Shape) :=
  [("get-name", .resp (.ascii 32) .uint), ("get-symbol", .resp (.ascii 32) .uint), ("get-decimals", .resp .uint .uint),
   ("get-token-uri", .resp (.opt (.utf8 256)) .uint)]

/-- `T` is a correct standard token in the world `w`, for calls with at least `depth` levels of nesting left. -/
structure Sip010 (w : World) (T : Token) (depth : Nat) : Prop where
  declared : ∀ fd, w.find T.contract "transfer" = some fd →
    fd.kind = .pub ∧ fd.params.length = 4 ∧ fd.types = [.uint, .principal, .principal, .opt (.buff 34)]
  transfer : ∀ (d : Nat) (ctx : Ctx) (s : State) (a : Nat) (src dst : Principal) (memo : Option Value), T.needs s →
    (callN w (d + depth) true ctx T.contract "transfer" (transferArgs a src dst memo) s).Sat fun v s' =>
      v = .ok (.bool true) ∧ T.may ctx src ∧ TokenMoved T.contract T.name s src dst a s' ∨ (∃ n, v = .err (.uint n)) ∧ s' = s
  balance : ∀ (d : Nat) (ctx : Ctx) (s : State) (p : Principal), T.needs s →
    (callN w (d + depth) true ctx T.contract "get-balance" [.principal p] s).Sat fun v s' => v = .ok (.uint (T.balance s p)) ∧ s' = s
  supply : ∀ (d : Nat) (ctx : Ctx) (s : State), T.needs s →
    (callN w (d + depth) true ctx T.contract "get-total-supply" [] s).Sat fun v s' => v = .ok (.uint (T.supply s)) ∧ s' = s
  info : ∀ (d : Nat) (ctx : Ctx) (s : State), w.Typed s → ∀ f ∈ sip010Info,
    (callN w (d + depth) true ctx T.contract f.1 [] s).Sat fun v s' => (∃ x, v = .ok x) ∧ f.2.holds v = true ∧ s' = s

/-- A transfer succeeds if the sender may make it, has enough and isn't the recipient, and the amount isn't zero. The other conditions are
the VM's: no balance reaches 2^128, and nor does the total that this sender has moved in the current allowance's scope. -/
def Token.Delivers (w : World) (T : Token) (depth : Nat) : Prop :=
  ∀ (d : Nat) (ctx : Ctx) (s : State) (a : Nat) (src dst : Principal) (memo : Option Value), T.needs s →
    (Shape.opt (.buff 34)).holds (memo.elim .none .some) = true → T.may ctx src → a ≠ 0 → src ≠ dst → a ≤ T.spendable s src →
    T.spendable s dst + a ≤ maxUint → tooMuchMoved s src T.contract T.name a = false →
    ∃ s', callN w (d + depth) true ctx T.contract "transfer" (transferArgs a src dst memo) s = .ok (.ok (.bool true)) s' ∧
      TokenMoved T.contract T.name s src dst a s'

/-- What a call to `transfer`, named `x`, can have done: it succeeded, returned an error or aborted. -/
theorem Sip010.transferred {w : World} {T : Token} {depth : Nat} (h : Sip010 w T depth) {d : Nat} {ctx : Ctx} {s : State} {a : Nat}
    {src dst : Principal} {memo : Option Value} {x : Out Value} (ht : T.needs s)
    (hx : callN w (d + depth) true ctx T.contract "transfer" (transferArgs a src dst memo) s = x) :
    (∃ s', x = .ok (.ok (.bool true)) s' ∧ T.may ctx src ∧ TokenMoved T.contract T.name s src dst a s') ∨
      (∃ n, x = .ok (.err (.uint n)) s) ∨ ∃ e, x = .abort e s := by
  rcases Out.Sat.use hx (h.transfer d ctx s a src dst memo ht) with ⟨v, t, rfl, ⟨rfl, hm, m⟩ | ⟨⟨n, rfl⟩, rfl⟩⟩ | ⟨e, t, rfl⟩
  · exact .inl ⟨t, rfl, hm, m⟩
  · exact .inr (.inl ⟨n, rfl⟩)
  · exact .inr (.inr ⟨e, by rw [callN_abort (fun fd hf => (h.declared fd hf).1) hx]⟩)

/-- What `transfer` can leave, whatever it is given and however it is called: nothing changed, or an allowed transfer. It is for
`Limits.Trust`, which lets `callN_staysWithin` extend a fact about `transfer` to everything that calls it. -/
theorem Sip010.leaves {w : World} {T : Token} {depth : Nat} (h : Sip010 w T depth) {P : State → Prop} {d : Nat} {inter : Bool} {ctx : Ctx}
    {args : List Value} {s : State} (ht : T.needs s) (hi : inter = true ∨ ctx.self = T.contract) (h0 : P s)
    (hP : ∀ src dst a s', T.may ⟨ctx.sender, (callee inter ctx T.contract).caller, (callee inter ctx T.contract).caller⟩ src →
      TokenMoved T.contract T.name s src dst a s' → P s') : (callN w d inter ctx T.contract "transfer" args s).Leaves P := by
  have run : ∀ u v, (callee inter ctx T.contract).caller = v → ctx.sender = u →
      (callN w (d + depth + 1) true ⟨u, v, v⟩ T.contract "transfer" args s).Leaves P := by
    rintro u v rfl rfl
    refine callN_takes h0 fun fd hf hl ht' => ?_
    obtain ⟨hk, hn, hy⟩ := h.declared fd hf
    rw [hn] at hl
    rcases args with _ | ⟨a, _ | ⟨p, _ | ⟨q, _ | ⟨m, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
    simp only [hy, takes, Bool.and_eq_true, clar_typed] at ht'
    obtain ⟨⟨a, rfl⟩, ⟨p, rfl⟩, ⟨q, rfl⟩, hm, -⟩ := ht'
    have k : ∃ memo : Option Value, m = memo.elim .none .some := by
      rcases hm with rfl | ⟨b, rfl, -⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some b, rfl⟩
    obtain ⟨memo, rfl⟩ := k
    have t := h.transfer (d + 1) ⟨ctx.sender, (callee inter ctx T.contract).caller, (callee inter ctx T.contract).caller⟩ s a p q memo ht
    rw [show d + 1 + depth = d + depth + 1 by omega] at t
    refine Out.Sat.leaves t (fun fd hf => (h.declared fd hf).1) ?_ h0
    rintro v t (⟨-, hm, m⟩ | ⟨-, rfl⟩)
    · exact hP p q a t hm m
    · exact h0
  refine callN_leaves_deeper (depth + 1) ?_
  have pub : ∀ fd, w.find T.contract "transfer" = some fd → fd.kind ≠ .priv := fun fd hf => by rw [(h.declared fd hf).1]; decide
  obtain ⟨u, v, x⟩ := ctx
  have r := run u _ rfl rfl
  rw [callN_ext _ _ _ _ _ _ _ pub] at r
  cases inter
  · obtain rfl : x = T.contract := hi.resolve_left Bool.false_ne_true
    exact r
  · rw [show d + (depth + 1) = d + depth + 1 from rfl, callN_ext _ _ _ _ _ _ _ pub]; exact r

end Clarity
