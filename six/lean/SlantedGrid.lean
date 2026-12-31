import Shifts

/-!
# A possibly very oblique grid

A bound on the two step lengths suffices. No lower bound on the angle
between them is required. Only finiteness of a route is asserted.
-/

noncomputable section
namespace Ngon.Six.Transport
open Set Complex
open scoped ComplexConjugate

def stride (θ : ℝ) := 6 * θ
structure Small (θ : ℝ) : Prop where
  pos : 0 < θ
  short : θ ≤ 1/2000
  gap : 2 * stride θ ≤ depth

variable {b θ : ℝ}

theorem Small.width (h : Small θ) : 0 < stride θ := mul_pos (by norm_num) h.pos
theorem Small.bound (h : Small θ) : 4 * stride θ ≤ 12/1000 := by
  linarith [h.gap,depth_le]

theorem close_circle (t : ℝ) : ‖circle t - 1‖ ≤ |t| := by
  rw [circle,mul_comm,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem E_im (h : Small θ) : 0 < (E θ).im := by
  rw [E,circle,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.pos]) (by linarith [h.short,Real.pi_gt_three])

def w (b θ : ℝ) := conj (E θ) * v b θ

theorem v_ne (hb : Allowed b) (h : Small θ) : v b θ ≠ 0 := by
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro he
    have hi := E_im h
    rw [← he,one_im] at hi
    exact lt_irrefl _ hi
  · apply sub_ne_zero.mpr
    intro he
    have hh : b = -b := congrArg Complex.im he
    linarith [hb.1]

theorem v_strict (hb : Allowed b) (h : Small θ) : ‖v b θ‖ < stride θ := by
  have he : ‖1-E θ‖ ≤ 3*θ := by
    rw [norm_sub_rev]
    have hs : |3*θ| = 3*θ := abs_of_pos (by linarith [h.pos])
    exact (close_circle (3*θ)).trans_eq hs
  have ha : ‖centre b - centre (-b)‖ ≤ 19/10 :=
    (norm_sub_le _ _).trans (by linarith [centre_norm hb (Or.inl rfl),centre_norm hb (Or.inr rfl)])
  rw [v,norm_mul,stride]
  exact (mul_le_mul he ha (norm_nonneg _) (by linarith [h.pos])).trans_lt (by linarith [h.pos])

theorem v_small (hb : Allowed b) (h : Small θ) : ‖v b θ‖ ≤ stride θ :=
  (v_strict hb h).le

theorem w_small (hb : Allowed b) (h : Small θ) : ‖w b θ‖ ≤ stride θ := by
  rw [w,norm_mul,norm_conj,E_norm,one_mul]
  exact v_small hb h

def grid (b θ : ℝ) : AddSubgroup ℂ where
  carrier := {z | ∃ m n : ℤ, z = m • v b θ + n • w b θ}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨m,n,rfl⟩ ⟨i,j,rfl⟩
    exact ⟨m+i,n+j,by rw [add_smul,add_smul]; abel⟩
  neg_mem' := by
    rintro _ ⟨m,n,rfl⟩
    exact ⟨-m,-n,by rw [neg_smul,neg_smul]; abel⟩

theorem grid_shift {x : ℂ} (hx : x ∈ grid b θ) : Shift b θ x := by
  obtain ⟨m,n,rfl⟩ := hx
  have hw : Shift b θ (w b θ) := by
    simpa [w,← inv_eq_conj (E_norm θ)] using (basic b θ).rot (-1)
  exact ((basic b θ).int m).add (hw.int n)

theorem grid_coordinates (hv : v b θ ≠ 0) (hi : (E θ).im ≠ 0) (z : ℂ) :
    ∃ l r : ℝ, z = l • v b θ + r • w b θ := by
  let a := z / v b θ
  let r := a.im / (conj (E θ)).im
  let l := a.re - r * (conj (E θ)).re
  have he : a = (l : ℂ) + (r : ℂ) * conj (E θ) := by
    apply Complex.ext
    · simp [l]
    · simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_add,zero_mul,add_zero]
      exact (div_mul_cancel₀ _ (show (conj (E θ)).im ≠ 0 by simp [hi])).symm
  have hx : z = a * v b θ := (div_mul_cancel₀ _ hv).symm
  refine ⟨l,r,?_⟩
  rw [hx, he, add_mul, mul_assoc, real_smul, real_smul, w]

theorem coordinates (hb : Allowed b) (h : Small θ) (z : ℂ) :
    ∃ l r : ℝ, z = l • v b θ + r • w b θ :=
  grid_coordinates (v_ne hb h) (E_im h).ne' z

def snap (b θ l r : ℝ) := round l • v b θ + round r • w b θ

private theorem error {r : ℝ} {x : ℂ} (hx : ‖x‖ ≤ r) (t : ℝ) :
    ‖round t • x - t • x‖ ≤ 1/2 * r := by
  rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [abs_sub_comm]
  exact mul_le_mul (abs_sub_round _) hx (norm_nonneg _) (by norm_num)

theorem snap_bound {s : ℝ} (hv : ‖v b θ‖ ≤ s) (hw : ‖w b θ‖ ≤ s) (l r : ℝ) :
    ‖snap b θ l r - (l • v b θ + r • w b θ)‖ ≤ s := by
  rw [snap, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [error hv l, error hw r])

theorem snap_error (hb : Allowed b) (h : Small θ) (l r : ℝ) :
    ‖snap b θ l r - (l • v b θ + r • w b θ)‖ ≤ stride θ :=
  snap_bound (v_small hb h) (w_small hb h) l r

theorem round_grid (hb : Allowed b) (h : Small θ) (z : ℂ) :
    ∃ t ∈ grid b θ, ‖t-z‖ ≤ stride θ := by
  obtain ⟨l,r,he⟩ := coordinates hb h z
  exact ⟨snap b θ l r,⟨_,_,rfl⟩,he ▸ snap_error hb h l r⟩

end Ngon.Six.Transport
