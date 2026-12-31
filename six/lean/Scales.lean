import Patches

/-!
# The same sequence of scales for positive and signed patterns

Choose b = σ/m. The period and the number of whole pieces stay
constant. Only the centre separation and the stripes change.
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

def sigma : ℝ := 1/(6*seed 7)

theorem seed_pos : 0 < seed 7 := (Transport.unit_interval (by decide : 7 ≤ 7)).2.2

theorem sigma_pos : 0 < sigma := div_pos one_pos (mul_pos (by norm_num) seed_pos)

theorem sigma_lower : 1/24 ≤ sigma := by
  have hh : seed 7 ≤ 4 := by
    have he := Complex.im_le_norm (D^2)
    rw [norm_pow,unit,one_pow] at he
    change 4 * (D^2).im ≤ 4
    linarith
  rw [sigma]
  exact one_div_le_one_div_of_le (mul_pos (by norm_num) seed_pos) (by linarith)

def height (m : ℕ) := sigma/m

variable {b r : ℝ} {m : ℕ}

theorem height_identity (hm : 0 < m) : (m:ℝ) * height m = sigma := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [height,mul_div_cancel₀ _ hm'.ne']

theorem height_positive (hm : 0 < m) : 0 < height m :=
  div_pos sigma_pos (by exact_mod_cast hm)

theorem height_shift (hm : 0 < m) : Shift (height m) (angle 7) (1/6) := by
  have he : (m:ℝ) * (seed 7 * height m) = 1/6 := by
    rw [mul_left_comm,height_identity hm,sigma,← mul_div_assoc,mul_one]
    have hh := seed_pos
    field_simp
  have ho : Order 7 := ⟨by decide,by decide⟩
  have h := (Shift.base (height m) ho (Supports.mult (dvd_refl 7)) ho.pos).nat m
  rw [nsmul_eq_mul,← ofReal_natCast,← ofReal_mul,he] at h
  simpa using h

theorem height_indices (hm : 0 < m) :
    (delta (height m))⁻¹ < ↑(32*m : ℕ) := by
  have hb := height_positive hm
  have hd := delta_lower hb
  rw [inv_lt_iff_one_lt_mul₀ (by linarith : 0 < delta (height m))]
  push_cast
  have he := height_identity hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  nlinarith [sigma_lower,mul_lt_mul_of_pos_left hd hm']

theorem room_at {c : ℂ} (hr : 0 < r) (hc : ball c r ⊆ interior W)
    (hb : 0 < b) (h : 16*b < r) : Room (delta b) c r (16*b/r) := by
  refine ⟨by linarith [delta_lower hb],hc,by positivity,(div_lt_one hr).mpr h,?_⟩
  rw [div_mul_cancel₀ _ hr.ne',delta]
  have hs : Real.sin (alpha 7) < 1 := by
    have h₁ := Transport.Tight.angle_bounds (by decide : 7 ≤ 7)
    have h₂ := Real.sin_le (x := alpha 7) h₁.1.le
    norm_num [alpha] at h₂
    norm_num [alpha]
    linarith [Real.pi_lt_d2]
  nlinarith

theorem height_eventually (hr : 0 < r) :
    ∃ M : ℕ, 0 < M ∧ ∀ m ≥ M, tiny (height m) ∧ 16 * height m < r := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1000*sigma) (16*sigma/r))
  have h₁ := (max_lt_iff.mp hM).1
  have h₂ := (div_lt_iff₀ hr).mp (max_lt_iff.mp hM).2
  have h₃ : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith [sigma_pos])
  refine ⟨M,h₃,?_⟩
  intro m hm
  have hh : (M:ℝ) ≤ m := by exact_mod_cast hm
  have he : (0:ℝ) < m := by exact_mod_cast h₃.trans_le hm
  refine ⟨⟨height_positive (h₃.trans_le hm),?_⟩,?_⟩
  · rw [height,div_le_iff₀ he]
    linarith
  · rw [height,← mul_div_assoc,div_lt_iff₀ he]
    nlinarith

end Ngon.Six.Seven
