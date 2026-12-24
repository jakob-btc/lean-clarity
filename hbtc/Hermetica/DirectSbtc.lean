import Hermetica.Timeline
import Hermetica.Always

/-!
# Direct calls to sBTC

A `Timeline` has calls to the nine contracts, and puts all else under `elsewhere`, with a rule on the sBTC of the vault or the reserves. For
the calls that users make to sBTC itself, that rule is proved here, so it is an assumption about sBTC's own protocol only.
-/
namespace Hermetica
open Clarity
set_option maxRecDepth 20000

def sbtcCalls : List Fn := [(sbtc, "transfer"), (sbtc, "transfer-many"), (SbtcWithdrawal.contract.id, "initiate-withdrawal-request")]
def holders : List Principal := [reserve, reserveFund, vault]
def NotLowered (R : Principal) (s t : State) : Prop := spendable s R ≤ spendable t R

theorem NotLowered.tracks (R : Principal) {cells : List Cell} (h : .ft sbtc "sbtc-token" ∉ cells) : Tracks cells (NotLowered R) where
  only c := by rw [NotLowered, spendable, spendable, c.ft _ _ h]; exact Nat.le_refl _
  trans := Nat.le_trans

theorem direct_transfer (R : Principal) (d : Nat) (inter : Bool) (ctx : Ctx) (args : List Value) (s : State) (ho : ctx.Outside [R])
    (hi : inter = true ∨ ctx.self = sbtc) : (callN hbtc d inter ctx sbtc "transfer" args s).Leaves (NotLowered R s) := by
  refine deeper 1 ?_
  have run : ∀ u v, u ≠ R → v ≠ R → (callN hbtc (d + 1) true ⟨u, v, v⟩ sbtc "transfer" args s).Leaves (NotLowered R s) := by
    intro u v hu hv
    refine callN_takes (Nat.le_refl _) fun fd hf hl ht => ?_
    simp only [clar_find, Option.some.injEq] at hf
    subst hf
    rcases args with _ | ⟨a, _ | ⟨p, _ | ⟨q, _ | ⟨m, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
    simp only [takes, Bool.and_eq_true, clar_typed] at ht
    obtain ⟨⟨a, rfl⟩, ⟨p, rfl⟩, ⟨q, rfl⟩, hm, -⟩ := ht
    have k : ∃ memo : Option Value, m = memo.elim .none .some := by
      rcases hm with rfl | ⟨b, rfl, -⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some b, rfl⟩
    obtain ⟨memo, rfl⟩ := k
    refine Out.Sat.leaves (sbtc_transfer d ⟨u, v, v⟩ a p q memo s) (by decide +kernel) ?_ (Nat.le_refl _)
    rintro w t (⟨-, hp, m⟩ | ⟨⟨-, rfl⟩, -⟩)
    · have : R ≠ p := by rcases hp with rfl | rfl <;> first | exact Ne.symm hu | exact Ne.symm hv
      show s.ft sbtc "sbtc-token" R ≤ t.ft sbtc "sbtc-token" R
      rw [m.ft]
      by_cases e : R = q
      · subst e; rw [ite_eq_left ⟨rfl, rfl, rfl⟩]; exact Nat.le_add_right _ _
      · rw [ite_eq_right (fun h => e h.2.2), ite_eq_right (fun h => this h.2.2)]; exact Nat.le_refl _
    · exact Nat.le_refl _
  obtain ⟨u, v, x⟩ := ctx
  simp only [Ctx.Outside, List.mem_singleton] at ho
  cases inter
  · obtain rfl : x = sbtc := by simpa using hi
    have := run u v ho.1 ho.2.1
    rwa [callN_ext _ _ _ _ _ _ _ (by decide +kernel)] at this
  · have := run u x ho.1 ho.2.2
    rw [callN_ext _ _ _ _ _ _ _ (by decide +kernel)] at this ⊢; exact this

def manyLimits (R : Principal) : Limits where
  cells := []
  trusted := [(sbtc, "transfer")]
  avoid := [R]

theorem many_checked : holders.all (fun R => staysWithin hbtc sbtc "transfer-many" (manyLimits R)) = true := by decide +kernel

def directCells : List Cell := [.ft sbtc "sbtc-token", .ft sbtc "sbtc-token-locked", .supply sbtc "sbtc-token", .supply sbtc "sbtc-token-locked",
  .var SbtcRegistry.contract.id "last-withdrawal-request-id", .map SbtcRegistry.contract.id "withdrawal-requests"]

theorem direct_cells : sbtcCalls.all (fun x => changesOnly hbtc x.1 x.2 directCells) = true := by decide +kernel

/-- Whatever a user or a contract other than `R` calls there, `R` keeps its sBTC, … -/
theorem direct_kept {R : Principal} (hR : R ∈ holders) {p : Principal} {f : String} (hf : (p, f) ∈ sbtcCalls) (d : Nat) (sender caller : Principal)
    (hs : sender ≠ R) (hc : caller ≠ R) (args : List Value) (s : State) (h : Typed s) :
    (contractCall hbtc (d + 12) sender caller p f args s).Leaves (NotLowered R s) := by
  simp only [sbtcCalls, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact direct_transfer R _ _ _ args s ⟨by simpa, by simpa, by simpa⟩ (.inl rfl)
  · refine callN_staysWithin (List.all_eq_true.1 many_checked R hR) (NotLowered.tracks R (by simp [manyLimits])) ?_ _ _
      ⟨by simpa [manyLimits], by simpa [manyLimits], by simpa [manyLimits]⟩ args s
    intro p g hg d inter ctx args s ho hi
    simp only [manyLimits, List.mem_singleton, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact direct_transfer R d inter ctx args s ho hi
  · refine callN_takes (Nat.le_refl _) fun fd hf hl ht => ?_
    simp only [clar_find, Option.some.injEq] at hf
    subst hf
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, reduceCtorEq, Nat.reduceEqDiff] at hl
    simp only [takes, Bool.and_eq_true, clar_typed] at ht
    obtain ⟨⟨a, rfl⟩, ⟨_, _, rfl, ⟨b, rfl, -⟩, _, _, h1, ⟨w, rfl, -⟩, h2⟩, ⟨fee, rfl⟩, -⟩ := ht
    cases h1; cases h2
    refine Out.Sat.leaves (withdraw (d + 6) ⟨sender, caller, caller⟩ a fee b w s h.counts) (by decide +kernel) ?_ (Nat.le_refl _)
    rintro v s' (⟨n, -, q⟩ | ⟨-, rfl⟩)
    · rw [NotLowered, q.spent, ite_eq_right (Ne.symm hs)]; exact Nat.le_refl _
    · exact Nat.le_refl _

/-- … and nothing of the nine contracts changes. So such a call is an `elsewhere` step that meets the rules of properties 15 and 17. -/
theorem direct_elsewhere {p : Principal} {f : String} (hf : (p, f) ∈ sbtcCalls) (d : Nat) (sender caller : Principal) (args : List Value)
    (s : State) (h : Typed s) : Elsewhere s ((contractCall hbtc d sender caller p f args s).result s).2 := by
  have c := callN_changesOnly (List.all_eq_true.1 direct_cells _ hf) d ⟨sender, caller, caller⟩ args s
  have k : ChangedOnly directCells s ((contractCall hbtc d sender caller p f args s).result s).2 :=
    Out.Leaves.result (P := ChangedOnly directCells s) c (.refl)
  have o : ∀ c ∈ ours, (∀ n, .var c n ∉ directCells) ∧ ∀ n, .map c n ∉ directCells := by
    intro c hc
    have : c ≠ SbtcRegistry.contract.id := fun e => absurd (e ▸ hc) (by decide +kernel)
    simp [directCells, this]
  exact ⟨fun c hc => funext fun n => k.var _ _ ((o c hc).1 n), fun c hc => funext fun n => k.map _ _ ((o c hc).2 n),
    funext fun n => funext fun q => congrFun (k.ft token n (by simp [directCells, clar_find])) q, funext fun n => k.supply token n (by simp [directCells, clar_find]),
    Nat.le_of_eq k.block.1.symm, (h.call ..).result h⟩

check_axioms direct_kept
check_axioms direct_elsewhere

end Hermetica
