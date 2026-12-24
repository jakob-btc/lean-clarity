import Examples.Contracts

/-!
# Example: a market that sells NFTs for STX

`market.clar` holds each item that is for sale. Three things matter to its users. Whoever buys an item pays its seller the
price, in the same call (`buy`). An item on offer is there to be sold, after any calls by anyone (`always_held`). And whoever
has the price can buy it (`can_buy`).
-/
namespace Examples
open Clarity

abbrev market := Market.contract.id
attribute [clar_find] market

/-! ## Reading the state -/

structure Listing where
  seller : Principal
  price : Nat

def Listing.value (l : Listing) : Value := .tuple [("price", .uint l.price), ("seller", .principal l.seller)]
/-- Item `id` is for sale, as `l` says. -/
def ForSale (s : State) (id : Nat) (l : Listing) : Prop := s.map market "listings" (.uint id) = some l.value
def owner (s : State) (id : Nat) : Option Principal := s.nft market "item" (.uint id)

/-- An entry is a listing, since storage holds values of its declared types. -/
theorem read_listing {s : State} (h : world.Typed s) (id : Nat) : s.map market "listings" (.uint id) = none ∨ ∃ l, ForSale s id l := by
  refine (h.map market "listings" rfl (.uint id)).imp_right fun ⟨v, hv, ht⟩ => ?_
  simp only [clar_typed] at ht
  obtain ⟨_, _, rfl, ⟨p, rfl⟩, _, _, h, ⟨q, rfl⟩, h'⟩ := ht
  cases h; cases h'
  exact ⟨⟨q, p⟩, hv⟩

/-- Every item for sale is held by the market. -/
structure Held (s : State) : Prop where
  typed : world.Typed s
  held : ∀ id l, ForSale s id l → owner s id = some market

/-! ## Each function -/

/-- Item `id` went to `to`, and is for sale as `l` says, or not at all. No other item or listing changed. -/
structure Handed (s : State) (id : Nat) (to : Principal) (l : Option Listing) (s' : State) : Prop where
  owner : ∀ i, owner s' i = if i = id then some to else owner s i
  listing : ∀ i, s'.map market "listings" (.uint i) = if i = id then l.map Listing.value else s.map market "listings" (.uint i)

/-- `price` STX went from `src` to `dst`, and nobody else's STX changed. -/
structure PaidStx (s : State) (src dst : Principal) (price : Nat) (s' : State) : Prop where
  apart : src ≠ dst
  enough : price ≤ s.stx src
  stx : ∀ p, s'.stx p = if p = dst then s.stx dst + price else if p = src then s.stx src - price else s.stx p

/-- `offer` hands the sender's own item to the market. -/
theorem offer (d : Nat) (ctx : Ctx) (id price : Nat) (s : State) :
    (callN world (d + 4) true ctx market "offer" [.uint id, .uint price] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ owner s id = some ctx.sender ∧ Handed s id market (some ⟨ctx.sender, price⟩) s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_run
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, by simp_all [owner, clar_find], fun i => by simp [owner, clar, clar_find], fun i => by
        simp [clar, clar_find, Listing.value]⟩

/-- `cancel` gives an item back to its seller, who alone can call it. -/
theorem cancel (d : Nat) (ctx : Ctx) (id : Nat) (s : State) (h : world.Typed s) :
    (callN world (d + 4) true ctx market "cancel" [.uint id] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ (∃ l, ForSale s id l ∧ l.seller = ctx.sender) ∧ Handed s id ctx.sender none s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  have h1 := read_listing h id
  simp only [clar_find, ForSale, Listing.value] at h1 ⊢
  rcases h1 with h1 | ⟨l, h1⟩ <;> clar_run [h1]
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, ⟨l, h1, (by simp_all)⟩, fun i => by simp_all [owner, clar, clar_find], fun i => by simp [clar, clar_find]⟩

/-- **Whoever buys an item gets it, and pays its seller the listed price**, or nothing happens. -/
theorem buy (d : Nat) (ctx : Ctx) (id : Nat) (s : State) (h : world.Typed s) :
    (callN world (d + 4) true ctx market "buy" [.uint id] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ (∃ l, ForSale s id l ∧ PaidStx s ctx.sender l.seller l.price s') ∧ Handed s id ctx.sender none s' ∨
        (∃ e, v = .err e) ∧ s' = s := by
  have h1 := read_listing h id
  simp only [clar_find, ForSale, Listing.value] at h1 ⊢
  rcases h1 with h1 | ⟨l, h1⟩ <;> clar_run [h1]
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, ⟨l, h1, ‹_›, Nat.le_of_not_lt ‹_›, fun p => by simp [clar]⟩, fun i => by simp [owner, clar, clar_find],
        fun i => by simp [clar, clar_find]⟩

theorem mint_item (d : Nat) (ctx : Ctx) (id : Nat) (s : State) :
    (callN world (d + 4) true ctx market "mint" [.uint id] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ s'.map = s.map ∧ owner s id = none ∧ (∀ i, i ≠ id → owner s' i = owner s i) ∨
        (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_run
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, rfl, by simp_all [owner, clar_find], fun i hi => by simp [owner, clar, clar_find, hi]⟩

theorem transfer_item (d : Nat) (ctx : Ctx) (id : Nat) (to : Principal) (s : State) :
    (callN world (d + 4) true ctx market "transfer" [.uint id, .principal to] s).Sat fun v s' =>
      v = .ok (.bool true) ∧ s'.map = s.map ∧ owner s id = some ctx.sender ∧ (∀ i, i ≠ id → owner s' i = owner s i) ∨
        (∃ e, v = .err e) ∧ s' = s := by
  simp only [clar_find]
  clar_run
  all_goals first
    | exact .inr ⟨⟨_, rfl⟩, rfl⟩
    | exact .inl ⟨rfl, rfl, by simp_all [owner, clar_find], fun i hi => by simp [owner, clar, clar_find, hi]⟩

/-! ## Any number of calls -/

/-- Every public function of the market. -/
inductive Trade where
  | mint (id : Nat)
  | transfer (id : Nat) (to : Principal)
  | offer (id price : Nat)
  | cancel (id : Nat)
  | buy (id : Nat)

/-- The state that a call leaves, whether it succeeds or not. The caller may be a user or another contract. -/
def Trade.run (d : Nat) (ctx : Ctx) (s : State) (x : Trade) : State :=
  let send f args := ((callN world (d + 4) true ctx market f args s).result s).2
  match x with
  | .mint id => send "mint" [.uint id]
  | .transfer id to => send "transfer" [.uint id, .principal to]
  | .offer id price => send "offer" [.uint id, .uint price]
  | .cancel id => send "cancel" [.uint id]
  | .buy id => send "buy" [.uint id]

theorem Listing.value_inj {a b : Listing} (h : a.value = b.value) : a = b := by
  cases a; cases b; simp_all [Listing.value]

theorem Held.handed {s t : State} (h : Held s) (ht : world.Typed t) {id : Nat} {to : Principal} {l : Option Listing} (r : Handed s id to l t)
    (hl : l = none ∨ to = market) : Held t where
  typed := ht
  held i k hk := by
    have e := (r.listing i).symm.trans hk
    rw [r.owner i]
    split at e <;> rename_i hi
    · rw [ite_eq_left hi]
      rcases hl with rfl | rfl
      · cases e
      · rfl
    · rw [ite_eq_right hi]; exact h.held i k e

/-- When only an item that is not for sale changes hands, the rest stays as it was. -/
theorem Held.other {s t : State} (h : Held s) (ht : world.Typed t) {id : Nat} (hm : t.map = s.map) (ho : ∀ i, i ≠ id → owner t i = owner s i)
    (hn : owner s id ≠ some market) : Held t where
  typed := ht
  held i l hl := by
    have hl : ForSale s i l := by simpa only [ForSale, hm] using hl
    have e := h.held i l hl
    rw [ho i fun hi => hn (hi ▸ e), e]

theorem Held.step {s : State} (h : Held s) (d : Nat) (ctx : Ctx) (hu : ctx.sender ≠ market) (x : Trade) :
    Held (x.run d ctx s) := by
  have typed f args := (h.typed.call world.declared (d + 4) ctx market f args).result h.typed
  unfold Trade.run
  cases x with
  | mint id =>
    simp only
    rcases (mint_item d ctx id s).result with ⟨_, hm, hn, ho⟩ | ⟨_, r⟩
    · exact h.other (typed ..) hm ho (by simp [hn])
    · exact r.symm ▸ h
  | transfer id to =>
    simp only
    rcases (transfer_item d ctx id to s).result with ⟨_, hm, hn, ho⟩ | ⟨_, r⟩
    · exact h.other (typed ..) hm ho (by simp [hn, hu])
    · exact r.symm ▸ h
  | offer id price =>
    simp only
    rcases (offer d ctx id price s).result with ⟨_, _, r⟩ | ⟨_, r⟩
    · exact h.handed (typed ..) r (.inr rfl)
    · exact r.symm ▸ h
  | cancel id =>
    simp only
    rcases (cancel d ctx id s h.typed).result with ⟨_, _, r⟩ | ⟨_, r⟩
    · exact h.handed (typed ..) r (.inl rfl)
    · exact r.symm ▸ h
  | buy id =>
    simp only
    rcases (buy d ctx id s h.typed).result with ⟨_, _, r⟩ | ⟨_, r⟩
    · exact h.handed (typed ..) r (.inl rfl)
    · exact r.symm ▸ h

/-- **After any calls by anyone, in any order, the market holds every item that is for sale.** -/
theorem always_held {s : State} (h : Held s) (d : Nat) (calls : List (Ctx × Trade)) (hu : ∀ t ∈ calls, t.1.sender ≠ market) :
    Held (calls.foldl (fun s t => t.2.run d t.1 s) s) := by
  induction calls generalizing s with
  | nil => exact h
  | cons t rest ih => exact ih (h.step d t.1 (hu t (by simp)) t.2) fun t' ht => hu t' (by simp [ht])

/-- A new market has nothing for sale. -/
theorem held_at_first {s : State} (ht : world.Typed s) (h : ∀ k, s.map market "listings" k = none) : Held s :=
  ⟨ht, fun i l hl => by simp [ForSale, h] at hl⟩

/-- **Whoever has the price of an item for sale can buy it.** `Balanced` holds on every chain. -/
theorem can_buy {s : State} (h : Held s) (hb : Balanced s) {id : Nat} {l : Listing} (hl : ForSale s id l) (user : Principal) (hu : user ≠ market)
    (hs : user ≠ l.seller) (h0 : 0 < l.price) (ha : l.price ≤ s.stx user) :
    ((transact world 20 user market "buy" [.uint id] s).result s).1 = some (.ok (.bool true)) := by
  have hc := hb.stxFits hs ha
  have h1 := h.held id l hl
  have h2 : ¬ l.price = 0 := by omega
  have h3 : ¬ s.stx user < l.price := by omega
  have h4 : ¬ market = user := fun e => hu e.symm
  simp only [ForSale, Listing.value, owner, clar_find] at hl h1 h4 ⊢
  clar_step [hl, h1, h2, h3, h4, hs, ne_eq, hc, Nat.add_zero, Nat.lt_irrefl]
  rfl

end Examples

check_axioms Examples.buy
check_axioms Examples.always_held
check_axioms Examples.can_buy
