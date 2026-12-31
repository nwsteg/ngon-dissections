import BandDisk

/-!
# One inward row in every quadrant

Every noninitial entry is strictly closer to the middle or already
inside the core. The bound is uniform in all entries of the row.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)


variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ} {m : Iso}
variable {f g : ℂ → ℤ}
variable {j : ℕ} {p d z : ℂ} {x y a l : ℝ}

theorem Setup.bounds (h : Setup N n r b) (hj : 0 < j) (hj' : j < r) :
    alpha n ≤ j * alpha n ∧ j * alpha n ≤ Real.pi/2-alpha n := by
  have hn := h.five
  have he := h.short
  have ht := (angle_bound hn).1
  have hm : 2 * ((j:ℝ)+1) ≤ n := by exact_mod_cast (show 2*(j+1) ≤ n by omega)
  have hv : (n:ℝ)*alpha n = Real.pi :=
    mul_div_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))
  have hj : (1:ℝ) ≤ j := by exact_mod_cast hj
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hm ht.le]

theorem Setup.slopes (h : Setup N n r b) (hj : 0 < j) (hj' : j < r) :
    slope n ≤ Real.cos (j*alpha n) ∧ slope n ≤ Real.sin (j*alpha n) := by
  obtain ⟨hl,hu⟩ := h.bounds hj hj'
  obtain ⟨hp,hp'⟩ := angle_bound h.five
  constructor
  · rw [Tight.slope,← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hu
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hl

theorem Setup.short_inside (h : Setup N n r b) (hp : p ∈ body N)
    (hd : ‖d‖ = 1) (hx : slope n*‖p‖ ≤ dot p d) (hl : 0 < l) (hl' : l ≤ slope n/10) :
    p - l • d ∈ body N := by
  have hn := h.five
  have hN := h.size
  have hs := slope_positive hn
  have hc : slope n ≤ Real.cos (alpha n) := by
    simpa using (h.slopes (j := 1) (by decide) h.count).1
  have he := Real.sin_sq_add_cos_sq (alpha n)
  rw [← Tight.slope] at he
  have hr := long_step (OddFour.body_size hp) hs (by nlinarith) hd hx
  have hq : ‖p - slope n • d‖ ≤ Real.cos (alpha n) := by nlinarith
  have ha : alpha N ≤ alpha n := div_le_div_of_nonneg_left Real.pi_pos.le
    (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hN)
  have hm := apothem_disk_of_three (n := N) (by omega) (hq.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (angle_bound (hn.trans hN)).1.le
      (by linarith [(angle_bound hn).1,(angle_bound hn).2]) ha))
  let t := l / slope n
  have ht : 0 ≤ t := (div_pos hl hs).le
  have ht' : t ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
  have hw := OddFour.body_convex N hp hm (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
  rw [sub_smul,one_smul,smul_sub,smul_smul,show t * slope n = l from div_mul_cancel₀ _ hs.ne',
    show p - t • p + (t • p - l • d) = p - l • d by abel] at hw
  exact hw

theorem Setup.direction (h : Setup N n r b) (hj : 0 < j) (hj' : j < r)
    (hp : quadrant x y z) :
    slope n * ‖z-O‖ ≤ dot (z-O) (Tight.direction x y (j*alpha n)) := by
  obtain ⟨hc,hv⟩ := h.slopes hj hj'
  have hh := mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im (z-O))
    (slope_positive h.five).le
  have h' := mul_le_mul_of_nonneg_right hc (abs_nonneg (z-O).re)
  have h'' := mul_le_mul_of_nonneg_right hv (abs_nonneg (z-O).im)
  rw [hp.1,hp.2] at hh
  rw [hp.1] at h'
  rw [hp.2] at h''
  dsimp only [Tight.direction,dot]
  linarith only [hh,h',h'']

end Ngon.Six.Bands
