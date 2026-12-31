import Optimal

/-!
# The heptagon, with its left edge vertical

An elementary three-point obstruction for rotations about opposite
points on the imaginary axis. Only three real parts are needed.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate

def D : ℂ := root 7
def P : Set ℂ := body 7
def G : ℝ := (D^3).re
def A : ℝ := D.re
def B : ℝ := (D^2).re

theorem power : D^7 = 1 := (Transport.primitive (by decide : 0 < 7)).pow_eq_one
theorem unit : ‖D‖ = 1 := (Transport.primitive (by decide : 0 < 7)).norm'_eq_one (by decide)

theorem powers (k : ℕ) : (D^k).re = Real.cos (2*Real.pi*k/7) := by
  simpa [D] using OddFour.root_re 7 k

theorem third : G = -Real.cos (alpha 7) := by
  rw [G,powers,← Real.cos_pi_sub]
  congr 1
  norm_num [alpha]
  ring

theorem fourth : (D^4).re = G := by
  rw [powers,G,powers]
  push_cast
  rw [← Real.cos_two_pi_sub (2*Real.pi*3/7)]
  ring_nf

theorem fifth : (D^5).re = B := by
  rw [powers,B,powers]
  push_cast
  rw [← Real.cos_two_pi_sub (2*Real.pi*2/7)]
  ring_nf

theorem sixth : (D^6).re = A := by
  rw [powers,A,← pow_one D,powers]
  push_cast
  rw [← Real.cos_two_pi_sub (2*Real.pi*1/7)]
  ring_nf

theorem first : A = Real.cos (2*Real.pi/7) := by simpa [A] using powers 1

theorem second : B = -Real.sin (Real.pi/14) := by
  rw [B,powers]
  push_cast
  rw [show 2*Real.pi*2/7 = Real.pi - (Real.pi/2-Real.pi/14) by ring,
    Real.cos_pi_sub,Real.cos_pi_div_two_sub]

theorem leftward : G ≤ -(898/1000) := by
  rw [third]
  exact neg_le_neg (Transport.apothem (by decide : 7 ≤ 7))

theorem rightward : 59/100 ≤ A := by
  rw [first]
  nlinarith [Real.pi_lt_d2,Real.pi_pos,Real.one_sub_sq_div_two_le_cos (x := 2*Real.pi/7)]

theorem west : B < -(1/5) := by
  let x := Real.pi/14
  have hx : 22/100 < x := by unfold x; linarith [Real.pi_gt_d2]
  have hx' : x ≤ 23/100 := by unfold x; linarith [Real.pi_lt_d2]
  have hh := Real.sin_bound (x := x) (by rw [abs_of_pos (by linarith : 0 < x)]; linarith)
  rw [abs_of_pos (by linarith : 0 < x)] at hh
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ x) hx' 3
  have h₅ := pow_le_pow_left₀ (by linarith : 0 ≤ x) hx' 5
  rw [second]
  change -Real.sin x < _
  linarith [(abs_le.mp hh).1]

theorem east : 1/5 < A + B := by
  rw [second]
  linarith [rightward, Real.sin_le (x := Real.pi/14) (by positivity),Real.pi_lt_d2]

theorem left {z : ℂ} (hz : z ∈ P) : G ≤ z.re := by
  rw [third]
  have h := OddFour.left_bound (by decide : 5 ≤ 7) (by decide) hz
  rwa [Pentagon.complexToPlane_apply_zero] at h

theorem rotate {z : ℂ} (hz : z ∈ P) (k : ℕ) : D^k * z ∈ P := by
  apply Transport.Tight.root_symmetry (by decide : 0 < 7) _ hz
  rw [← pow_mul,Nat.mul_comm,pow_mul,power,one_pow]

theorem tip (k : ℕ) : D^k ∈ P := by
  have he : (D^k)^7 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,power,one_pow]
  exact subset_convexHull ℝ _ (OddFour.root_vertex (by decide : 0 < 7) he)

theorem mirrored {z : ℂ} : conj z ∈ P ↔ z ∈ P := OddFour.conj_mem_body

theorem D_eq : D = circle (angle 7) := Transport.root_circle _

theorem D_four : D^4 = -circle (alpha 7) := by
  rw [D,OddFour.root_pow]
  have ht : 2*Real.pi*(↑(4:ℕ) : ℝ)/↑(7:ℕ) = Real.pi + alpha 7 := by
    norm_num [alpha]
    ring
  rw [ht,
    ofReal_add,add_mul,exp_add,exp_pi_mul_I,neg_one_mul]
  rfl

theorem increment (b : ℝ) :
    (1-D) * (b*I) = -((2*Real.sin (alpha 7)*b : ℝ) : ℂ) * D^4 := by
  let a := alpha 7
  have he : D = circle a * circle a := by
    rw [D_eq,Transport.Tight.alpha_eq,two_mul,Transport.circle_add]
  have hw : circle a * conj (circle a) = 1 := by
    rw [← Transport.circle_neg,← Transport.circle_add,add_neg_cancel,Transport.circle_zero]
  have hi : circle a - conj (circle a) = 2 * (Real.sin a:ℂ) * I := by
    rw [sub_conj,circle,exp_ofReal_mul_I_im,ofReal_mul,ofReal_ofNat]
  rw [D_four,he,neg_mul_neg,ofReal_mul,ofReal_mul,ofReal_ofNat]
  change (1-circle a * circle a) * (b*I) = 2 * (Real.sin a:ℂ) * b * circle a
  rw [show 1-circle a*circle a = -circle a * (circle a - conj (circle a)) by
    linear_combination hw.symm,hi]
  ring_nf
  rw [I_sq]
  ring

end Ngon.Six.Seven
