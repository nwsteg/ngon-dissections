import Scales

/-!
# Positive packings approach full area at the smallest signed period

Every member of the sequence has the very same rotation angles.
Only the centres vary. Each member also admits signed covers of the
heptagon and the 14-gon. None admits a nonnegative exact cover.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Filter
open Transport (Cut)
open Pentagon (complexToPlane)
open scoped Classical
open Views (Slots ExactPeriod SignedCount)
open Transport (Order Shift Supports seed)
open Transport.Tight (Data tiny)

def deficit (U : Set ℂ) := area P - 6 * area U

structure Witness (b : ℝ) : Prop where
  small : tiny b
  period : ExactPeriod (moves b) 7
  signed : ∃ f, SignedCount 7 (moves b) f
  twice : ∃ f, SignedCount 14 (moves b) f
  negative : ∀ f, RealCover (moves b) f → ∃ x, f x < 0
  loss : ∀ U, Ordinary (moves b) U → b/50 < deficit U

variable {b r t : ℝ} {m : ℕ} {c : ℂ} {U : Set ℂ}

theorem at_scale (hm : 0 < m) (hb : tiny (height m)) :
    Witness (height m) := by
  have ho : Order 7 := ⟨by decide,by decide⟩
  have h₁ : Data 7 7 (height m) := ⟨by decide,le_rfl,dvd_refl _,ho,hb⟩
  have h₂ : Data 14 7 (height m) := ⟨by decide,by decide,by decide,ho,hb⟩
  exact ⟨hb,Transport.Tight.exact _ ho.pos,
    h₁.six (Supports.mult (dvd_refl _)) (height_shift hm),
    h₂.six (Supports.double (by decide : Odd 7) (dvd_refl _)) (height_shift hm),
    fun _ => must_subtract hb,fun _ hu => by unfold deficit; linarith [hu.fixed_bound hb]⟩

theorem Room.coverage (h : Room (delta b) c r t) :
    ∃ a, Ordinary (moves b) (trim (prototype b c t a)) ∧
      deficit (trim (prototype b c t a)) ≤ 2*t*area P := by
  obtain ⟨a,hc,hp,he⟩ := h.good
  have hw := mul_pos (sq_pos_of_pos (sub_pos.mpr h.upper)) positive_P
  refine ⟨a,hp.ordinary hc (by linarith),?_⟩
  rw [deficit,hp.trimmed_area hc]
  linarith [mul_nonneg (sq_nonneg t) positive_P.le]

theorem ordinary_rate (hc : ball c r ⊆ interior W) (hr : 0 < r)
    (hb : 0 < b) (hh : 16*b < r) :
    ∃ U, Ordinary (moves b) U ∧ deficit U ≤ (32*area P/r)*b := by
  obtain ⟨a,hu,he⟩ := (room_at hr hc hb hh).coverage
  exact ⟨_,hu,he.trans_eq (by ring)⟩

theorem sequence :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, Witness (height m) ∧
      ∃ U, Ordinary (moves (height m)) U ∧ Patches (448*m) U ∧
        sigma/50 < m * deficit U ∧ m * deficit U ≤ C := by
  obtain ⟨c,r,hr,hc⟩ := wedge_room
  obtain ⟨M,hM,hm⟩ := height_eventually hr
  refine ⟨(32*area P/r)*sigma, mul_pos (div_pos (mul_pos (by norm_num) positive_P) hr)
    sigma_pos,M,hM,?_⟩
  intro m h
  obtain ⟨hb,hh⟩ := hm m h
  have hp := hM.trans_le h
  have hw := at_scale hp hb
  have he := room_at hr hc hb.1 hh
  obtain ⟨a,hu,ha⟩ := he.coverage
  have hn := he.count a (height_indices hp)
  have hi : (0:ℝ) < m := by exact_mod_cast hp
  refine ⟨hw,_,hu,hn.mono (by omega),?_,?_⟩
  · have ht := mul_lt_mul_of_pos_left (hw.loss _ hu) hi
    rwa [← mul_div_assoc,height_identity hp] at ht
  · refine (mul_le_mul_of_nonneg_left ha hi.le).trans_eq ?_
    rw [← height_identity hp]
    ring

theorem arbitrarily_close {ε : ℝ} (he : 0 < ε) :
    ∃ b U, Witness b ∧ Ordinary (moves b) U ∧
      (1-ε) * area P < 6 * area U ∧ 6 * area U < area P := by
  obtain ⟨C,hC,M,hM,h⟩ := sequence
  have hp := mul_pos he positive_P
  obtain ⟨m,hm⟩ := exists_nat_gt (max (M:ℝ) (C/(ε*area P)))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hm
  have hl' : M < m := by exact_mod_cast hl
  obtain ⟨hw,U,hu,_,_,ha⟩ := h m hl'.le
  have hh := (div_lt_iff₀ hp).mp hr
  have hi : (0:ℝ) < m := by exact_mod_cast hM.trans hl'
  have ht := lt_of_mul_lt_mul_left (ha.trans_lt hh) hi.le
  refine ⟨_,_,hw,hu,?_,?_⟩
  · unfold deficit at ht
    linarith
  · linarith [hu.fixed_bound hw.small,hw.small.1]

end Ngon.Six.Seven
