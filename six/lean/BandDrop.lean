import BandSlope

/-!
# Uniform inward descent at every position of a row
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
variable {j : ℕ} {x y : ℝ} {z : ℂ}

theorem Setup.powered (h : Setup N n r b) (hs : Sign x) (j : ℕ) :
    circle (x * (j*angle n)) ^ N = 1 := by
  have hz : circle (j * angle n) ^ N = 1 := by
    obtain ⟨m,hm⟩ := h.divides
    rw [Frequencies.wave_pow,← root_circle,hm,pow_mul,← pow_mul _ j n,Nat.mul_comm j n,
      pow_mul,(primitive h.order.pos).pow_eq_one,one_pow,one_pow]
  rcases hs with rfl|rfl
  · rw [one_mul,hz]
  · rw [neg_one_mul,circle_neg,← map_pow,hz,map_one]

theorem Setup.drop (h : Setup N n r b) (hx : Sign x) (hy : Sign y)
    (hj : 0 < j) (hj' : j < r) (hp : quadrant x y z) (hz : z ∈ shape N) :
    let w := arc (centre (y*b)) (face x y * (j * angle n)) z
    w ∈ shape N ∧ (‖w-O‖ ≤ 6/10 ∨ ‖w-O‖ ^ 2 ≤ ‖z-O‖ ^ 2 - gain n b) := by
  let a := j*alpha n
  let l := 2*b*Real.sin a
  have hb := h.small.1
  have ha := slope_positive h.five
  have hd := direction_norm hx hy a
  have hp' := h.direction hj hj' hp
  have h₁ : 2*b*slope n ≤ l :=
    mul_le_mul_of_nonneg_left (h.slopes hj hj').2 (by positivity)
  have h₂ : 0 < l := lt_of_lt_of_le (by positivity) h₁
  have h₃ : l ≤ slope n / 10 :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2*b) (Real.sin_le_one a)).trans h.narrow
  have hq := h.short_inside hz hd hp' h₂ h₃
  have he := short_step_bound ha (Real.sin_le_one _) hd hp' h₂ h₃ h₁
  have hc := relative hx hy a b z
  rw [show 2*a = j*angle n by unfold a; rw [alpha_eq]; ring] at hc
  rw [← hc] at hq he
  simp only [norm_mul,circle_norm,one_mul] at he
  have hw := root_symmetry (lt_of_lt_of_le h.order.pos h.size) (h.powered (hx.face hy) j) hq
  rw [← mul_assoc,← circle_add,add_neg_cancel,circle_zero,one_mul] at hw
  exact ⟨hw,he⟩

theorem Setup.gain (h : Setup N n r b) : 0 < Tight.gain n b :=
  mul_pos h.small.1 (sq_pos_of_pos (slope_positive h.five))

theorem Setup.full (h : Setup N n r b) : ∃ k, shape N ⊆ layer N n b k := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / Tight.gain n b)
  have hh := (div_lt_iff₀ h.gain).mp hm
  refine ⟨m,fun z hz => ⟨hz,?_⟩⟩
  have hx : ‖z-O‖ ≤ 1 := OddFour.body_size hz
  nlinarith [norm_nonneg (z-O)]

theorem Setup.lower (h : Setup N n r b) (hx : Sign x) (hy : Sign y) (hj : 0 < j) (hj' : j < r)
    (hu : U ⊆ layer N n b (k+1)) (hq : ∀ z ∈ U, quadrant x y z) :
    arc (centre (y*b)) (j * (face x y * angle n)) '' U ⊆ layer N n b k := by
  rintro _ ⟨z,hz,rfl⟩
  rw [mul_left_comm (j:ℝ)]
  obtain ⟨hm,hc⟩ := h.drop hx hy hj hj' (hq z hz) (hu hz).1
  refine ⟨hm,?_⟩
  rcases hc with hc|hc
  · have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h.gain.le
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr hc).trans (by linarith)
  · have hh := (hu hz).2
    rw [Nat.cast_succ] at hh
    linarith

end Ngon.Six.Bands
