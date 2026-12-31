import Remainder

/-!
# An odd cycle in the regular polygon

Taking every k-th vertex suffices. The shorter result with one dimension
lost also covers powers of two.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Finset Module Kernel
open scoped ComplexConjugate Classical

variable {K : Subfield ℂ} {L : Type*} [AddCommGroup L]

theorem odd_zero (K : Subfield ℂ) [Module K L] {v : L} {m : ℕ} (hm : Odd m)
    (x : ℕ → L) (hs : ∀ j, x j = v ∨ x j = -v) (hz : ∑ j ∈ range m, x j = 0) :
    v = 0 := by
  by_contra hv
  let a := (range m).filter (fun j => x j = v)
  let b := (range m).filter (fun j => ¬ x j = v)
  have ha : ∑ j ∈ a, x j = (a.card : K) • v := by
    rw [Nat.cast_smul_eq_nsmul, ← sum_const]
    exact sum_congr rfl fun j hj => (mem_filter.mp hj).2
  have hb : ∑ j ∈ b, x j = -((b.card : K) • v) := by
    rw [Nat.cast_smul_eq_nsmul, ← smul_neg, ← sum_const]
    exact sum_congr rfl fun j hj => (hs j).resolve_left (mem_filter.mp hj).2
  have e : ∑ j ∈ a, x j + ∑ j ∈ b, x j = 0 :=
    (sum_filter_add_sum_filter_not _ (fun j => x j = v) x).trans hz
  rw [ha, hb, ← sub_eq_add_neg, sub_eq_zero] at e
  have hc : (a.card : K) = (b.card : K) := smul_left_injective K hv e
  have hc' : a.card = b.card := by exact_mod_cast hc
  have he : a.card + b.card = m :=
    (card_filter_add_card_filter_not (s := range m) (fun j => x j = v)).trans (card_range _)
  obtain ⟨k,hk⟩ := hm
  omega

theorem zero_on_cycle {r : ℂ} {p : ℂ →+ L} (K : Subfield ℂ) [Module K L]
    (hs : ∀ j : ℕ, p (r^j) = p 1 ∨ p (r^j) = -p 1)
    {n m k : ℕ} (hr : IsPrimitiveRoot r n) (hn : n = k * m) (hk : 0 < k)
    (hm : Odd m) (hlt : 1 < m) (j : ℕ) : p (r^j) = 0 := by
  have hkn : k < n := by rw [hn]; exact lt_mul_of_one_lt_right hk hlt
  have hneq := hr.pow_ne_one_of_pos_of_lt hk.ne' hkn
  have hsum : ∑ i ∈ range m, (r^k)^i = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hneq)
    rw [zero_mul, geom_sum_mul, ← pow_mul, ← hn, hr.pow_eq_one, sub_self]
  have h0 : p 1 = 0 := odd_zero K hm (fun i => p ((r^k)^i))
    (fun i => by rw [← pow_mul]; apply hs) (by rw [← map_sum, hsum, map_zero])
  simpa [h0] using hs j

theorem rank_required {r d : ℂ} {a : ℕ} (hd : d ≠ 0)
    (hi : LinearIndependent K (fun j : Fin a => r^j.val))
    (V : Submodule K ℂ) [FiniteDimensional K V]
    (hp : ∀ j : ℕ, d * r^j ∈ V) : a ≤ finrank K V := by
  have hm : LinearIndependent K (fun j : Fin a => d * r^j.val) :=
    hi.map' (LinearMap.mulLeft K d) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hd))
  have hle : Submodule.span K (Set.range (fun j : Fin a => d * r^j.val)) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hp _)
  simpa only [finrank_span_eq_card hm, Fintype.card_fin] using Submodule.finrank_mono hle

theorem almost_required {r d : ℂ} {a : ℕ} (hd : d ≠ 0)
    (hi : LinearIndependent K (fun j : Fin a => r^j.val))
    (V : Submodule K ℂ) [FiniteDimensional K V]
    (hp : ∀ j : ℕ, project V d (r^j) = project V d 1 ∨
      project V d (r^j) = -project V d 1) :
    a ≤ finrank K V + 1 := by
  let W := Submodule.span K ({d} : Set ℂ)
  have hw : d ∈ V ⊔ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have hsub : V ≤ V ⊔ W := le_sup_left
  have hx (j : ℕ) : d * r^j ∈ V ⊔ W := by
    have eq : project V d 1 = V.mkQ d := by
      change V.mkQ (d * 1) = _
      rw [mul_one]
    have hj := hp j
    rw [eq] at hj
    change V.mkQ (d * r^j) = V.mkQ d ∨ V.mkQ (d * r^j) = -V.mkQ d at hj
    rcases hj with hj|hj
    · have hh := hsub ((Submodule.Quotient.eq V).mp hj)
      simpa only [sub_add_cancel] using (V ⊔ W).add_mem hh hw
    · rw [← map_neg] at hj
      have hh := hsub ((Submodule.Quotient.eq V).mp hj)
      simpa only [sub_add_cancel] using (V ⊔ W).add_mem hh ((V ⊔ W).neg_mem hw)
  have h1 := rank_required hd hi _ hx
  have h2 := V.finrank_sup_add_finrank_inf_eq W
  have h3 : finrank K W = 1 := finrank_span_singleton hd
  omega

variable {G I : Type*} [CommGroup G] [Fintype G] [Fintype I] [Countable K]
variable {R : Rot K G} {D : Plan G I} {c r : ℂ} {B : Bool × G → Mass}
variable {s : Bool} {a : ℕ}

theorem needs_more (he : Solves (moves R c D) r (target s) B)
    (hc : ‖c‖ = 1) (hr : minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0))
    (hk : 3 ≤ Fintype.card I) (hb : ∃ i, D.b i = 0)
    (hB : ∀ y, B y = 0 ∨ B y = 1)
    (hi : LinearIndependent K (fun j : Fin a => r^j.val)) :
    a ≤ Fintype.card I := by
  obtain ⟨rfl,d,hd,hdc,hlo⟩ := force he hc hr hk hb
  have hhi := almost_required hd hi _ (signs_mod he hB hk hc hdc)
  omega

/-- An odd factor improves the lower bound by one. -/
theorem needs_extra (he : Solves (moves R c D) r (target s) B)
    (hc : ‖c‖ = 1) (hr : minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0))
    (hk : 3 ≤ Fintype.card I) (hb : ∃ i, D.b i = 0)
    (hB : ∀ y, B y = 0 ∨ B y = 1)
    (hi : LinearIndependent K (fun j : Fin a => r^j.val))
    {n m k : ℕ} (hroot : IsPrimitiveRoot r n) (hn : n = k * m) (hpos : 0 < k)
    (hm : Odd m) (hlt : 1 < m) :
    a < Fintype.card I := by
  obtain ⟨rfl,d,hd,hdc,hlo⟩ := force he hc hr hk hb
  have hp := zero_on_cycle K (signs_mod he hB hk hc hdc) hroot hn hpos hm hlt
  exact lt_of_le_of_lt (rank_required hd hi (translations K (offsets D d))
    (fun j => (Submodule.Quotient.mk_eq_zero _).mp (hp j))) hlo

end Ngon.Six.Views
