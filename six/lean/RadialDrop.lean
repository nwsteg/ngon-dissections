import SmallCentre

/-!
# Moving into the inradius disk

The same unit vector gives a long step reaching the inradius disk
and a short step guaranteed to stay in the polygon by convexity.
The short step has a uniform decrease in squared radius outside
the middle disk.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate

variable {n N : ℕ} {b s l : ℝ} {p d : ℂ}

def slope (n : ℕ) := Real.sin (alpha n)
def gain (n : ℕ) (b : ℝ) := b * slope n ^ 2

theorem slope_pos (hn : 7 ≤ n) : 0 < slope n := by
  obtain ⟨h,h'⟩ := angle_bounds hn
  exact Real.sin_pos_of_pos_of_lt_pi h (by linarith)

theorem slopes (hn : 7 ≤ n) {a : ℝ} (ha : a = alpha n ∨ a = 2 * alpha n) :
    slope n ≤ Real.cos a ∧ slope n ≤ Real.sin a ∧ Real.sin a ≤ 2 * slope n := by
  obtain ⟨h,h'⟩ := angle_bounds hn
  have hl : alpha n ≤ a ∧ a ≤ 2 * alpha n := by rcases ha with rfl|rfl <;> constructor <;> linarith
  refine ⟨?_,?_,?_⟩
  · rw [slope,← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hl.1
  · refine (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hl.2).trans ?_
    rw [Real.sin_two_mul,← slope]
    exact mul_le_of_le_one_right (by have := slope_pos hn; positivity) (Real.cos_le_one _)

theorem slope_small (hn : 7 ≤ n) : 2 * slope n ^ 2 ≤ 1 := by
  have hh := (slopes hn (Or.inl rfl)).1
  have he := Real.sin_sq_add_cos_sq (alpha n)
  rw [← slope] at he
  nlinarith [slope_pos hn]

theorem gain_pos (hn : 7 ≤ n) (hb : tiny b) : 0 < gain n b :=
  mul_pos hb.1 (sq_pos_of_pos (slope_pos hn))

def dot (p d : ℂ) := p.re*d.re + p.im*d.im

theorem radial_sq (p d : ℂ) (s : ℝ) (hd : ‖d‖ = 1) :
    ‖p - s • d‖ ^ 2 = ‖p‖ ^ 2 - 2*s*dot p d + s^2 := by
  have hv : ‖d‖ ^ 2 = 1 := by rw [hd,one_pow]
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,real_smul,mul_re,mul_im,
    ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,dot] at hv ⊢
  linear_combination s^2*hv

theorem long_step (hp : ‖p‖ ≤ 1) (hs : 0 < s) (hs' : 2*s^2 ≤ 1)
    (hd : ‖d‖ = 1) (h : s*‖p‖ ≤ dot p d) :
    ‖p - s • d‖ ^ 2 ≤ 1-s^2 := by
  rw [radial_sq p d s hd]
  have he : 0 ≤ (1 - ‖p‖) * (1+‖p‖-2*s^2) :=
    mul_nonneg (by linarith) (by linarith [norm_nonneg p])
  linarith [mul_le_mul_of_nonneg_left h hs.le]

theorem short_step_bound (hs : 0 < s) (hs' : s ≤ 1) (hd : ‖d‖ = 1)
    (h : s*‖p‖ ≤ dot p d) (hl : 0 < l) (hl' : l ≤ s/10) (hb : 2*b*s ≤ l) :
    ‖p - l • d‖ ≤ 6/10 ∨ ‖p - l • d‖ ^ 2 ≤ ‖p‖ ^ 2 - b*s^2 := by
  by_cases hr : ‖p‖ ≤ 1/2
  · left
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl,hd,mul_one]
    linarith
  right
  rw [radial_sq p d l hd]
  have hh : s/2 ≤ dot p d := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hl.le,mul_le_mul_of_nonneg_left hl' hl.le,
    mul_le_mul_of_nonneg_left hb hs.le,mul_pos hl hs]

theorem apothem_le (hn : 7 ≤ n) (h : n ≤ N) :
    Real.cos (alpha n) ≤ RegularDissection.Fan.right N := by
  have hN : 7 ≤ N := hn.trans h
  obtain ⟨ha,ha'⟩ := angle_bounds hn
  refine Real.cos_le_cos_of_nonneg_of_le_pi (angle_bounds hN).1.le (by linarith) ?_
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact div_le_div_of_nonneg_left Real.pi_pos.le hp (by exact_mod_cast h)

theorem convex_step (hn : 7 ≤ n) (hN : n ≤ N) (hp : p ∈ body N)
    (hd : ‖d‖ = 1) (h : slope n*‖p‖ ≤ dot p d) (hl : 0 < l) (hl' : l ≤ slope n/10) :
    p - l • d ∈ body N := by
  have hs := slope_pos hn
  have hr := long_step (OddFour.body_size hp) hs (slope_small hn) hd h
  have he := Real.sin_sq_add_cos_sq (alpha n)
  rw [← slope] at he
  have hc := (slopes hn (Or.inl rfl)).1
  have hq : ‖p - slope n • d‖ ≤ Real.cos (alpha n) := by nlinarith
  have hm := apothem_disk (hn.trans hN) (hq.trans (apothem_le hn hN))
  let t := l / slope n
  have ht : 0 ≤ t := (div_pos hl hs).le
  have ht' : t ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
  have hw := OddFour.body_convex N hp hm (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  rw [sub_smul,one_smul,smul_sub,smul_smul,show t * slope n = l from div_mul_cancel₀ _ hs.ne',
    show p - t • p + (t • p - l • d) = p - l • d by abel] at hw
  exact hw

end Ngon.Six.Transport.Tight
