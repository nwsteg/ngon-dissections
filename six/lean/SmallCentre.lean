import SignedOrders

/-!
# A small pair of centres about the centre of symmetry

The real part of the centre in the original transport coordinates
is fixed. Translate the polygon by the same amount. A whole orbit
near its middle then fits even for a large angle.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate

/-- Normalized coordinates are obtained by subtracting O. -/
def O : ℂ := centre 0
def shape (n : ℕ) : Set ℂ := {z | z - O ∈ body n}
def tiny (b : ℝ) := 0 < b ∧ b ≤ 1/1000

structure Turns (b θ : ℝ) : Prop where
  small : tiny b
  tilt : (E θ).im ≠ 0

variable {b θ u : ℝ} {x y : ℂ} {n N : ℕ}

theorem tiny_sixth (hn : 7 ≤ n) (hq : Order n) :
    ∃ b, tiny b ∧ Shift b (angle n) (1/6) := by
  have hs := (unit_interval hn).2.2
  obtain ⟨m,hm⟩ := exists_nat_gt (1000 / seed n)
  have hp := (div_lt_iff₀ hs).mp hm
  have hh : 0 < 6 * ((m:ℝ) * seed n) := by linarith
  let b := 1 / (6 * ((m:ℝ)*seed n))
  have hb : tiny b := ⟨div_pos one_pos hh, (div_le_iff₀ hh).mpr (by linarith)⟩
  have he : (m:ℝ) * (seed n * b) = 1/6 := by
    rw [← mul_assoc,show b = 1/(6*((m:ℝ)*seed n)) from rfl,← mul_div_assoc,mul_one,
      div_eq_div_iff hh.ne' (by norm_num : (6:ℝ) ≠ 0)]
    ring
  have h := (Shift.base b hq (Supports.mult (dvd_refl n)) hq.pos).nat m
  rw [nsmul_eq_mul,← ofReal_natCast,← ofReal_mul,he] at h
  exact ⟨b,hb,by simpa using h⟩

theorem angle_bounds (hn : 7 ≤ n) : 0 < alpha n ∧ 6 * alpha n < Real.pi := by
  have h : (6:ℝ) < n := by exact_mod_cast (show 6 < n by omega)
  have h' : (0:ℝ) < n := by linarith
  unfold alpha
  exact ⟨div_pos Real.pi_pos h', by
    rw [← mul_div_assoc,div_lt_iff₀ h']
    nlinarith [Real.pi_pos]⟩

theorem alpha_eq (n : ℕ) : angle n = 2 * alpha n := by
  unfold angle alpha
  ring

theorem turns (hn : 7 ≤ n) (hb : tiny b) : Turns b (angle n) := by
  obtain ⟨ha,ha'⟩ := angle_bounds hn
  refine ⟨hb,?_⟩
  rw [E,circle,exp_ofReal_mul_I_im,alpha_eq]
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

theorem centre_eq (u : ℝ) : centre u - O = u * I := by
  apply Complex.ext <;> simp [O,centre]

@[simp] theorem conj_O : conj O = O := by
  apply Complex.ext <;> simp [O,centre]

theorem symm_shape (n : ℕ) : Symmetric (shape n) := by
  intro x
  change conj x - O ∈ body n ↔ x - O ∈ body n
  simpa only [map_sub,conj_O] using (OddFour.conj_mem_body (n := n) (z := x-O))

theorem middle (hn : 7 ≤ n) (hx : ‖x-O‖ ≤ 85/100) : x ∈ interior (shape n) := by
  have hr : Room (shape n) (1/100) x := by
    intro v hv
    apply disk_in_body hn
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  exact hr.inside (by norm_num)

theorem centre_near (hb : tiny b) (hu : axis b u) : ‖centre u - O‖ ≤ 1/1000 := by
  rw [centre_eq,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  rcases hu with rfl|rfl <;> simpa [abs_of_pos hb.1] using hb.2

theorem norm_delta (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem v_bound (hb : tiny b) (θ : ℝ) : ‖v b θ‖ ≤ 4/1000 := by
  have hh : ‖centre b - centre (-b)‖ ≤ 2/1000 := by
    have h := norm_delta (centre b) O (centre (-b))
    rw [norm_sub_rev O] at h
    linarith [centre_near hb (.inl rfl), centre_near hb (.inr rfl)]
  have hs : ‖1 - E θ‖ ≤ 2 := by
    simpa [E_norm,one_add_one_eq_two] using norm_sub_le (1:ℂ) (E θ)
  rw [v,norm_mul]
  exact (mul_le_mul hs hh (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem w_bound (hb : tiny b) (θ : ℝ) : ‖w b θ‖ ≤ 4/1000 := by
  rw [w,norm_mul,norm_conj,E_norm,one_mul]
  exact v_bound hb θ

theorem Turns.rounded (h : Turns b θ) (x : ℂ) :
    ∃ y, ‖y-centre b‖ ≤ 4/1000 ∧ y-x ∈ grid b θ := by
  have hv : v b θ ≠ 0 := by
    apply mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
    · intro he
      exact h.tilt (by rw [← he,one_im])
    · intro he
      have hh : b = -b := congrArg Complex.im he
      linarith [h.small.1]
  obtain ⟨l,r,he⟩ := grid_coordinates hv h.tilt (centre b - x)
  let t := snap b θ l r
  refine ⟨x+t,?_,by rw [add_sub_cancel_left]; exact ⟨_,_,rfl⟩⟩
  rw [show x+t-centre b = t-(centre b-x) by abel,he]
  exact snap_bound (v_bound h.small θ) (w_bound h.small θ) l r

end Ngon.Six.Transport.Tight
