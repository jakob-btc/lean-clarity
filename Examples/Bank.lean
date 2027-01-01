import Clarity.Always
import Examples.Coin

/-!
# Example: a bank that can always pay

`coin.clar` is a token and `bank.clar` holds it for its users. These proofs never run the token's `transfer`: they use `token_correct`,
which says that it is a correct standard token. The last two theorems are the ones to
read: whatever users and other contracts call, in any order, the bank keeps enough coins to pay
everyone, and so a user can withdraw what they put in.
-/
namespace Examples
open Clarity

abbrev bank := Bank.contract.id
attribute [clar_find] bank

clar_stop "coin.transfer"

/-! ## Reading the state -/

def key (p : Principal) : Value := .tuple [("owner", .principal p)]
def amountOf : Option Value → Nat
  | some (.tuple [(_, .uint a)]) => a
  | _ => 0
/-- What the bank owes a user. -/
def owed (s : State) (p : Principal) : Nat := amountOf (s.map bank "balances" (key p))
def total (s : State) : Nat := match s.var bank "total" with
  | some (.uint x) => x
  | _ => 0
def coins (s : State) (p : Principal) : Nat := s.ft coin "coin" p

/-! `world.Typed s` says that storage holds values of its declared types. No call can change that (`World.Typed.call`). -/

theorem read_total {s : State} (h : world.Typed s) : s.var bank "total" = some (.uint (total s)) := by
  obtain ⟨v, hv, ht⟩ := h.var bank "total" rfl
  simp only [clar_typed] at ht
  obtain ⟨n, rfl⟩ := ht
  simp [total, hv]

theorem read_balance {s : State} (h : world.Typed s) (p : Principal) : s.map bank "balances" (key p) = none ∨
    s.map bank "balances" (key p) = some (.tuple [("amount", .uint (owed s p))]) := by
  refine (h.map bank "balances" rfl (key p)).imp_right fun ⟨v, hv, ht⟩ => ?_
  simp only [clar_typed] at ht
  obtain ⟨_, _, rfl, ⟨n, rfl⟩, h⟩ := ht
  cases h
  simp [owed, hv, amountOf]

/-- The total is exactly the sum of what the bank owes its users, and the bank holds at least the total. -/
structure Solvent (s : State) : Prop where
  typed : world.Typed s
  sum : SumIs (owed s) (Examples.total s)
  held : Examples.total s ≤ coins s bank

/-! ## Each function

`clar_run` runs the contract and splits on each condition, leaving one goal for each way it can end. -/

/-- What a deposit or withdrawal does: the coins move, `user`'s entry becomes `n`, everyone else's stays, and the total
becomes `m`. `bank_changes` says that nothing else changes. -/
structure Booked (s : State) (user src dst : Principal) (a n m : Nat) (s' : State) : Prop where
  apart : src ≠ dst
  enough : a ≤ coins s src
  coins : ∀ p, coins s' p = if p = dst then coins s dst + a else if p = src then coins s src - a else coins s p
  entry : owed s' user = n
  others : ∀ p, p ≠ user → owed s' p = owed s p
  total : total s' = m

theorem Booked.of {s t : State} {user src dst : Principal} {a n m : Nat} (hm : TokenMoved coin "coin" s src dst a t) :
    Booked s user src dst a n m
      ((t.setMap bank "balances" (key user) (some (.tuple [("amount", .uint n)]))).setVar bank "total" (.uint m)) := by
  have e (p : Principal) : key p = key user ↔ p = user := by simp [key]
  have o (p : Principal) (hp : p ≠ user) : ((t.setMap bank "balances" (key user) (some (.tuple [("amount", .uint n)]))).setVar
      bank "total" (.uint m)).map bank "balances" (key p) = s.map bank "balances" (key p) := by
    simp [State.setMap, State.setVar, e, hp, hm.map]
  refine ⟨hm.distinct, hm.enough, hm.at', ?_, fun p hp => ?_, ?_⟩
  · simp [owed, State.setMap, State.setVar, amountOf]
  · simp only [owed, o p hp]
  · simp [Examples.total, State.setVar]

theorem owed_none {s : State} {p : Principal} (h : s.map bank "balances" (key p) = none) : owed s p = 0 := by
  simp [owed, h, amountOf]

/-- `deposit` moves the sender's coins to the bank and adds them to the sender's entry. -/
theorem deposit (d : Nat) (ctx : Ctx) (s : State) (h : world.Typed s) (a : Nat) :
    (callN world (d + 5) true ctx bank "deposit" [.uint a] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ Booked s ctx.sender ctx.sender bank a (owed s ctx.sender + a) (total s + a) s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  have h1 := read_total h
  have h2 := read_balance h ctx.sender
  simp only [clar_find, key] at h1 h2 ⊢
  rcases h2 with h2 | h2 <;> clar_run [h1, h2] <;> (
    generalize hx : callN world _ _ _ _ "transfer" _ _ = x
    rcases token_correct.transferred (memo := none) trivial hx with ⟨t, rfl, -, m⟩ | ⟨n, rfl⟩ | ⟨e, rfl⟩ <;> clear hx
    · clar_run [h1, h2, m.var, m.map]
      try rw [owed_none h2]
      exact .inl ⟨rfl, .of m⟩
    · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
    · clar_step)

/-- `withdraw` pays the sender from the bank, at most what the sender's entry holds. -/
theorem withdraw (d : Nat) (ctx : Ctx) (s : State) (h : world.Typed s) (a : Nat) :
    (callN world (d + 5) true ctx bank "withdraw" [.uint a] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ a ≤ owed s ctx.sender ∧
        Booked s ctx.sender bank ctx.sender a (owed s ctx.sender - a) (total s - a) s' ∨
      (∃ e, v = .err e) ∧ s' = s := by
  have h1 := read_total h
  have h2 := read_balance h ctx.sender
  simp only [clar_find, key] at h1 h2 ⊢
  rcases h2 with h2 | h2 <;> clar_run [h1, h2]
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | (generalize hx : callN world _ _ _ _ "transfer" _ _ = x
       rcases token_correct.transferred (memo := none) (s := s.clearMoved) trivial hx with
         ⟨t, rfl, -, m⟩ | ⟨n, rfl⟩ | ⟨e, rfl⟩ <;> clear hx
       · clar_run [h1, h2, m.var, m.map]
         all_goals first
           | exact .inr ⟨⟨_, rfl⟩, rfl⟩
           | (have := owed_none h2; have := m.positive; omega)
           | exact .inl ⟨rfl, ‹_›, .of m.inScope⟩
       · clar_step; exact .inr ⟨⟨_, rfl⟩, rfl⟩
       · clar_step)

/-- The bank writes only its total, its balances and the coins, whatever happens. This checks the source without
running it, and includes what the bank calls. -/
theorem bank_changes (f : String) (hf : f ∈ ["deposit", "withdraw"]) (d : Nat) (ctx : Ctx) (args : List Value) (s : State) :
    (callN world d true ctx bank f args s).Keeps [.var bank "total", .map bank "balances", .ft coin "coin"] s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact callN_changesOnly (by decide +kernel) ..

/-- The same on a chain that also has any other contracts `o`. The source check is still only about `world`. -/
theorem bank_changes_anywhere (o : World) (f : String) (hf : f ∈ ["deposit", "withdraw"]) (d : Nat) (ctx : Ctx) (args : List Value) (s : State) :
    (callN (world ++ o) d true ctx bank f args s).Keeps [.var bank "total", .map bank "balances", .ft coin "coin"] s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact callN_changesOnly_append (by decide +kernel) ..

/-! ## Any number of calls -/

/-- Every public function of the two contracts. -/
inductive Action where
  | deposit (a : Nat)
  | withdraw (a : Nat)
  | transfer (a : Nat) (src dst : Principal) (memo : Option Value)
  | mint (a : Nat) (to : Principal)

/-- The state that a call leaves, whether it succeeds or not. The caller may be a user or another contract. -/
def Action.run (d : Nat) (ctx : Ctx) (s : State) (x : Action) : State :=
  let send c f args := ((callN world (d + 5) true ctx c f args s).result s).2
  match x with
  | .deposit a => send bank "deposit" [.uint a]
  | .withdraw a => send bank "withdraw" [.uint a]
  | .transfer a src dst memo => send coin "transfer" (transferArgs a src dst memo)
  | .mint a to => send coin "mint" [.uint a, .principal to]

theorem mint (d : Nat) (ctx : Ctx) (s : State) (a : Nat) (to : Principal) :
    (callN world (d + 3) true ctx coin "mint" [.uint a, .principal to] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ (s'.var = s.var ∧ s'.map = s.map ∧ coins s bank ≤ coins s' bank) ∨ (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_run
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, rfl, rfl, by simp only [coins, clar_find, State.setFt, State.setSupply]; split <;> simp_all⟩

theorem Solvent.congr {s s' : State} (h : Solvent s) (ht : world.Typed s') (hv : s'.var = s.var) (hm : s'.map = s.map)
    (hc : coins s bank ≤ coins s' bank) : Solvent s' := by
  have e : owed s' = owed s := by funext p; simp only [owed, hm]
  have e' : Examples.total s' = Examples.total s := by simp only [Examples.total, hv]
  exact ⟨ht, by rw [e, e']; exact h.sum,
    by rw [e']; exact Nat.le_trans h.held hc⟩

/-- No call by anyone can leave the bank short. Only the bank's own code can act as the bank, and its one call as
itself is part of `withdraw`. -/
theorem Solvent.step {s : State} (h : Solvent s) (d : Nat) (ctx : Ctx) (hu : ctx.sender ≠ bank) (x : Action) :
    Solvent (x.run d ctx s) := by
  have typed c f args := (h.typed.call world.declared (d + 5) ctx c f args).result h.typed
  unfold Action.run
  cases x with
  | deposit a =>
    simp only
    rcases (deposit d ctx s h.typed a).result with ⟨_, r⟩ | ⟨_, r⟩
    · refine ⟨typed .., ?_, ?_⟩
      · refine h.sum.set ctx.sender r.others ?_
        have e := r.entry; have e' := r.total
        rw [e, e']; omega
      · have c := r.coins bank; have e := r.total; have := h.held
        simp only [ite_true] at c e; rw [c, e]; omega
    · exact r.symm ▸ h
  | withdraw a =>
    simp only
    rcases (withdraw d ctx s h.typed a).result with ⟨_, ha, r⟩ | ⟨_, r⟩
    · have ht := h.sum.one ctx.sender
      refine ⟨typed .., ?_, ?_⟩
      · refine h.sum.set ctx.sender r.others ?_
        have e := r.entry; have e' := r.total
        rw [e, e']; omega
      · have c := r.coins bank; have e := r.total; have := h.held
        simp only [ite_true, hu.symm, ite_false] at c e; rw [c, e]; omega
    · exact r.symm ▸ h
  | transfer a src dst memo =>
    simp only
    have ht := typed coin "transfer" (transferArgs a src dst memo)
    generalize hx : callN world _ _ _ _ "transfer" _ _ = x at ht ⊢
    rcases token_correct.transferred trivial hx with ⟨t, rfl, hs, m⟩ | ⟨n, rfl⟩ | ⟨e, rfl⟩
    · refine h.congr ht m.var m.map (m.kept fun e => hu (Eq.trans hs e.symm))
    · exact h
    · exact h
  | mint a to =>
    simp only
    rcases (mint (d + 2) ctx s a to).result with ⟨_, r⟩ | ⟨_, r⟩
    · exact h.congr (typed ..) r.1 r.2.1 r.2.2
    · exact r.symm ▸ h

/-- **After any calls by anyone, in any order, the bank can still pay everyone.** -/
theorem always_solvent {s : State} (h : Solvent s) (d : Nat) (calls : List (Ctx × Action))
    (hu : ∀ t ∈ calls, t.1.sender ≠ bank) : Solvent (calls.foldl (fun s t => t.2.run d t.1 s) s) := by
  induction calls generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih (h.step d t.1 (hu t (by simp)) t.2) fun t' ht => hu t' (by simp [ht])

/-- A newly deployed bank is solvent, and storage has its declared types, if there was nothing in its maps before. -/
theorem solvent_at_first (d : Nat) (s : State) (h : world.Fits s) (hm : ∀ k, s.map bank "balances" k = none) :
    ∃ s', world.deployAll d world s = .ok () s' ∧ Solvent s' := by
  refine ⟨_, rfl, World.typed_deployed world.declared (d := d) h rfl, ?_, ?_⟩
  · exact .zero fun p => by simp [owed, State.setVar, hm, amountOf]
  · exact Nat.zero_le _

/-- **While the bank is solvent, a user can withdraw any amount above zero, up to what they are owed, and receives it.**
`Balanced` holds on every chain: no contract can break it (`Balanced.transact`). -/
theorem can_withdraw {s : State} (h : Solvent s) (hb : Balanced s) (user : Principal) (hu : user ≠ bank) (a : Nat) (h0 : 0 < a)
    (ha : a ≤ owed s user) :
    let r := (transact world 20 user bank "withdraw" [.uint a] s).result s
    r.1 = some (.ok (.bool true)) ∧ coins r.2 user = coins s user + a ∧ owed r.2 user = owed s user - a := by
  suffices ok : ((transact world 20 user bank "withdraw" [.uint a] s).result s).1 = some (.ok (.bool true)) by
    rcases (withdraw 15 ⟨user, user, user⟩ s h.typed a).result with ⟨_, _, r⟩ | ⟨no, _⟩
    · exact ⟨ok, by have c := r.coins user; simp only [ite_true] at c; exact c, r.entry⟩
    · refine absurd ok ?_
      change ¬ ((callN world (15 + 5) true ⟨user, user, user⟩ bank "withdraw" [.uint a] s).result s).1 = _
      rcases no with no | ⟨e, no⟩ <;> rw [no] <;> simp
  have hc : coins s user + a ≤ maxUint :=
    hb.fits coin "coin" (src := bank) (Ne.symm hu) (by have := h.sum.one user; have := h.held; simp only [coins] at *; omega)
  have h1 := read_total h.typed
  have h2 : s.map bank "balances" (key user) = some (.tuple [("amount", .uint (owed s user))]) :=
    (read_balance h.typed user).resolve_left fun hn => by have := owed_none hn; omega
  have h3 := h.sum.one user
  have h4 : ¬ coins s bank < a := by have := h.held; omega
  have h5 : a ≤ Examples.total s := by omega
  have h6 : ¬ a = 0 := by omega
  have h7 : ¬ bank = user := fun e => hu e.symm
  have h8 : ¬ maxUint < a := by omega
  obtain ⟨t, sent, m⟩ := token_delivers 16 ⟨bank, bank, bank⟩ s.clearMoved a bank user none trivial rfl rfl
    h6 h7 (Nat.le_of_not_lt h4) hc (by simp [clar, h8])
  simp only [clar_find, key] at h1 h2 ⊢
  clar_step [h1, h2, ha]
  generalize hx : callN world _ _ _ _ "transfer" _ _ = x
  obtain rfl := hx.symm.trans sent
  clear hx
  clar_step [h1, h2, ha, h5, m.var, m.map, m.counted, token, Nat.add_zero, Nat.lt_irrefl]
  rfl

end Examples

check_axioms Examples.always_solvent
check_axioms Examples.solvent_at_first
check_axioms Examples.can_withdraw
check_axioms Examples.bank_changes
check_axioms Examples.bank_changes_anywhere
