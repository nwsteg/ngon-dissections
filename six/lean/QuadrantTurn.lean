import RadialDrop

/-!
# An inward pair of turns for every quadrant

Relative to a symmetry of the polygon, both turns make a short
displacement into the shape. The two displacements point in
different directions but share the same lower projection bound.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate

def Sign (r : ℝ) := r = 1 ∨ r = -1
def face (r s : ℝ) := -(r*s)
def quadrant (r s : ℝ) (z : ℂ) :=
  |(z-O).re| = r*(z-O).re ∧ |(z-O).im| = s*(z-O).im
def direction (r s a : ℝ) : ℂ := ⟨r * Real.cos a,s * Real.sin a⟩

variable {r s b a : ℝ} {n N : ℕ} {z : ℂ}

theorem Sign.face (hr : Sign r) (hs : Sign s) : Sign (Tight.face r s) := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num [Sign,Tight.face]

theorem Sign.axis (hs : Sign s) (b : ℝ) : axis b (s*b) := by
  rcases hs with rfl|rfl <;> simp [Transport.axis]

theorem direction_norm (hr : Sign r) (hs : Sign s) (a : ℝ) :
    ‖direction r s a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,normSq_apply]
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
    simp [direction] <;> nlinarith [Real.sin_sq_add_cos_sq a]

theorem direction_dot (hn : 7 ≤ n) (ha : a = alpha n ∨ a = 2 * alpha n)
    (h : quadrant r s z) :
    slope n * ‖z-O‖ ≤ dot (z-O) (direction r s a) := by
  obtain ⟨hc,hv,_⟩ := slopes hn ha
  have hh := mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im (z-O)) (slope_pos hn).le
  have h' := mul_le_mul_of_nonneg_right hc (abs_nonneg (z-O).re)
  have h'' := mul_le_mul_of_nonneg_right hv (abs_nonneg (z-O).im)
  rw [h.1,h.2] at hh
  rw [h.1] at h'
  rw [h.2] at h''
  dsimp only [direction,dot]
  linarith only [hh,h',h'']

theorem relative (hr : Sign r) (hs : Sign s) (a b : ℝ) (z : ℂ) :
    circle (-(face r s * (2*a))) *
      (arc (centre (s*b)) (face r s * (2*a)) z - O) =
      (z-O) - (2*b*Real.sin a) • direction r s a := by
  let t := face r s * (2*a)
  have hz : arc (centre (s*b)) t z - O =
      (centre (s*b)-O) + circle t * ((z-O)-(centre (s*b)-O)) := by unfold arc; ring
  change circle (-t) * (arc (centre (s*b)) t z - O) = _
  rw [hz, mul_add,← mul_assoc,← circle_add,neg_add_cancel,circle_zero,one_mul,centre_eq]
  apply Complex.ext <;>
    simp only [circle,real_smul,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
      I_re,I_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,direction,Real.sin_neg,Real.cos_neg] <;>
    unfold t face <;> rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
    simp [Real.sin_two_mul,Real.cos_two_mul_eq_one_sub] <;> ring

theorem root_symmetry (hN : 0 < N) {v p : ℂ} (hv : v ^ N = 1) (hp : p ∈ body N) :
    v*p ∈ body N := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i,hi,rfl⟩ := (primitive hN).eq_pow_of_pow_eq_one hv
  have h := RegularDissection.spin_mem (⟨i,hi⟩ : Fin N) hp
  rwa [RegularDissection.spin_complex] at h

theorem powered (hn : 7 ≤ n) (hN : n ∣ N) (ha : a = alpha n ∨ a = 2*alpha n)
    (hd : Sign r) : circle (r*(2*a)) ^ N = 1 := by
  have h := (primitive (show 0 < n by omega)).pow_eq_one
  rw [root_circle,alpha_eq] at h
  have hh : circle (2*a) ^ n = 1 := by
    rcases ha with rfl|rfl
    · exact h
    · rw [two_mul (2*alpha n),circle_add,mul_pow,h,one_mul]
  obtain ⟨k,hk⟩ := hN
  rw [hk,pow_mul]
  rcases hd with rfl|rfl
  · rw [one_mul,hh,one_pow]
  · rw [neg_one_mul,circle_neg,← map_pow,hh,map_one,one_pow]

theorem inward_pair (hn : 7 ≤ n) (hN : n ≤ N) (hv : n ∣ N) (hb : tiny b)
    (hr : Sign r) (hs : Sign s) (ha : a = alpha n ∨ a = 2*alpha n)
    (hq : quadrant r s z) (hz : z ∈ shape N) :
    let y := arc (centre (s*b)) (face r s * (2*a)) z
    y ∈ shape N ∧ (‖y-O‖ ≤ 6/10 ∨ ‖y-O‖ ^ 2 ≤ ‖z-O‖ ^ 2 - gain n b) := by
  let l := 2*b*Real.sin a
  have hd := direction_norm hr hs a
  have hp := direction_dot hn ha hq
  have h₁ : 2*b*slope n ≤ l :=
    mul_le_mul_of_nonneg_left (slopes hn ha).2.1 (by linarith [hb.1])
  have h₂ : 0 < l := (mul_pos (by linarith [hb.1] : 0 < 2*b) (slope_pos hn)).trans_le h₁
  have h₃ : l ≤ slope n / 10 := by
    have hh := mul_le_mul (show 2*b ≤ 2/1000 by linarith [hb.2]) (slopes hn ha).2.2
      ((slope_pos hn).le.trans (slopes hn ha).2.1) (by norm_num)
    unfold l
    linarith [slope_pos hn]
  have hq' := convex_step hn hN hz hd hp h₂ h₃
  have he := short_step_bound (slope_pos hn) (Real.sin_le_one _) hd hp h₂ h₃ h₁
  have hc := relative hr hs a b z
  rw [← hc] at hq' he
  simp only [norm_mul,circle_norm,one_mul] at he
  have hw := root_symmetry (by omega : 0 < N) (powered hn hv ha (hr.face hs)) hq'
  rw [← mul_assoc,← circle_add,add_neg_cancel,circle_zero,one_mul] at hw
  exact ⟨hw,he⟩

end Ngon.Six.Transport.Tight
