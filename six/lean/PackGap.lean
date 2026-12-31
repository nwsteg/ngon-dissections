import Pack

/-!
# An unconditional area loss in the natural one-parameter family
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Views (Slots)
open Transport.Tight (O tiny)

variable {U : Set ℂ} {b : ℝ}

theorem small_delta (h : tiny b) : delta b ≤ 1/10 := by
  unfold delta
  nlinarith [h.1,h.2,Real.sin_le_one (alpha 7)]

theorem delta_lower (h : 0 < b) : 4/5*b < delta b := by
  rw [delta,← a]
  exact mul_lt_mul_of_pos_right (by linarith [a_large]) h

theorem Pack.miss (h : Pack (moves b) U) (hd : 0 < delta b) :
    ∀ x, Band (delta b) x → x ∈ occupied (moves b) U →
      turn (-delta b) (turn (delta b) x) ∉ occupied (moves b) U := by
  have hf : ∀ z, mark U z ≠ 0 → ∀ i, moves b i z ∈ P := by
    intro z hz i
    have hm : z ∈ U := by by_contra hn; simp [mark,hn] at hz
    exact h.inside i ⟨z,hm,rfl⟩
  have hp (z : ℂ) : 0 ≤ mark U z := by unfold mark; split <;> norm_num
  intro x hx hx' hz
  have he := packing_bound hx hd (safe hf) (fun _ => hp _) (fun _ => hp _)
    (y := turn (delta b) x) (z := turn (-delta b) (turn (delta b) x)) rfl rfl
  simp only [← sum,h.value] at he
  have hb (z : ℂ) : mark (occupied (moves b) U) z ≤ 1 := by unfold mark; split <;> norm_num
  have hw := he.trans (hb _)
  simp [mark,hx',hz] at hw
  linarith

theorem Pack.loss (h : Pack (moves b) U) (hd : 0 < delta b) (hs : delta b ≤ 1/10) :
    delta b / 40 ≤ area (P \ occupied (moves b) U) :=
  Seven.gap hd hs h.meas (h.miss hd)

theorem Pack.fixed_bound (h : Pack (moves b) U) (hb : tiny b) :
    6 * area U + b/50 < area P := by
  have hh := h.loss (bounds hb).1 (small_delta hb)
  rw [h.gap,Views.slots_card] at hh
  norm_num at hh
  linarith [delta_lower hb.1]

theorem no_exact (hb : tiny b) (h : Pack (moves b) U) :
    area (occupied (moves b) U) < area P := by
  rw [h.area_eq,Views.slots_card]
  norm_num
  linarith [h.fixed_bound hb,hb.1]

end Ngon.Six.Seven
