import TurnOrder

/-!
# One height, independent of the order

For a vertex root ζ of order at least seven, the small positive
number 2 − ζ − ζ̄ contracts the translation subgroup. An integer
multiple of a contracted real displacement then fixes the height.
-/
noncomputable section
namespace Ngon.Six.Transport
open Complex
open OddFour (root)
open scoped ComplexConjugate

variable {n q : ℕ} {z x : ℂ} {b : ℝ}

def shrink (n : ℕ) := 2 - 2 * (root n).re
def seed (n : ℕ) := 4 * (root n ^ 2).im

theorem unit_interval (hn : 7 ≤ n) : 0 < shrink n ∧ shrink n < 1 ∧ 0 < seed n := by
  have h : (6 : ℝ) < n := by exact_mod_cast (show 6 < n by omega)
  have hp : (0 : ℝ) < n := by linarith
  have h₁ : 0 < angle n := div_pos (by positivity) hp
  have h₂ : angle n < Real.pi/3 := by
    rw [angle,div_lt_iff₀ hp]
    nlinarith [Real.pi_pos]
  have h₃ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h₁
  have h₄ := Real.cos_lt_cos_of_nonneg_of_le_pi h₁.le (by linarith [Real.pi_pos]) h₂
  rw [Real.cos_zero] at h₃
  rw [Real.cos_pi_div_three] at h₄
  have hr : (root n).re = Real.cos (angle n) := by
    rw [root_circle,circle,exp_ofReal_mul_I_re]
  have hi : (root n ^ 2).im = Real.sin (2 * angle n) := by
    rw [OddFour.root_pow,exp_ofReal_mul_I_im,angle]
    push_cast
    ring_nf
  unfold shrink seed
  rw [hr,hi]
  exact ⟨by linarith,by linarith,
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))⟩

theorem choose_factor {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (hd' : d < 1) :
    ∃ b : ℝ, Allowed b ∧ ∃ k m : ℕ, m * d^k * (s*b) = 1/6 := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1/4000) / s by positivity) hd'
  let t := d^k * s
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1/4000 := (lt_div_iff₀ hs).mp hk
  let m := ⌈(2/9)/t⌉₊
  have hlo : 2/9 ≤ (m : ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hhi : (m : ℝ)*t < 2/9+t := by
    have hm : (m : ℝ) < (2/9)/t + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ ht).mp (show (m : ℝ)-1 < (2/9)/t by linarith)]
  have hm : 0 < 6*((m : ℝ)*t) := by linarith
  refine ⟨1/(6*(m*t)),⟨(le_div_iff₀ hm).mpr (by linarith),
    (div_le_iff₀ hm).mpr (by linarith)⟩, k, m, ?_⟩
  rw [show (m:ℝ) * d^k * (s*(1/(6*(m*t)))) = ((m:ℝ)*t)/(6*(m*t)) by unfold t; ring]
  rw [div_eq_div_iff hm.ne' (by norm_num : (6:ℝ) ≠ 0)]
  ring

theorem Shift.contract (hx : Shift b (angle q) x) (hq : Order q)
    (hs : Supports n q) (hn : 0 < n) : Shift b (angle q) ((shrink n : ℂ)*x) := by
  have hz := (primitive hn).pow_eq_one
  have hc : conj (root n) ^ n = 1 := by rw [← map_pow,hz,map_one]
  have he : (shrink n : ℂ) = (1+1) - (root n + conj (root n)) := by
    rw [add_conj,shrink]
    push_cast
    ring
  rw [he,sub_mul,add_mul,add_mul,one_mul]
  exact (hx.add hx).sub ((hx.support hq hs hz).add (hx.support hq hs hc))

theorem Shift.real (b : ℝ) (hq : Order q) (hz : z^q = 1) :
    Shift b (angle q) (((4*z.im*b : ℝ)) : ℂ) := by
  have hc : (conj z)^q = 1 := by rw [← map_pow,hz,map_one]
  convert (Shift.diff b hq hz).sub (Shift.diff b hq hc) using 1
  have he : centre b - centre (-b) = (2*(b : ℂ))*I := by
    apply Complex.ext <;> simp [centre]; ring
  rw [← sub_mul, show 1-z-(1-conj z) = -(z-conj z) by ring,sub_conj,he]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem Shift.base (b : ℝ) (hq : Order q) (hs : Supports n q) (hn : 0 < n) :
    Shift b (angle q) ((seed n*b : ℝ) : ℂ) := by
  apply Shift.real b hq (z := root n ^ 2)
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  rcases hs (root n) (primitive hn).pow_eq_one with hz|hz
  · rw [hz,one_pow]
  · rw [← pow_mul,Nat.mul_comm,pow_mul,← neg_sq (root n), ← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]

theorem sixth (hn : 7 ≤ n) :
    ∃ b : ℝ, Allowed b ∧ ∀ q, Order q → Supports n q → Shift b (angle q) (1/6) := by
  obtain ⟨hd,hd',hs⟩ := unit_interval hn
  obtain ⟨b,hb,k,m,he⟩ := choose_factor hs hd hd'
  refine ⟨b,hb,?_⟩
  intro q hq hr
  have hn' : 0 < n := by omega
  have hp (i : ℕ) :
      Shift b (angle q) (((shrink n ^ i * (seed n*b) : ℝ)) : ℂ) := by
    induction i with
    | zero => rw [pow_zero,one_mul]; exact Shift.base b hq hr hn'
    | succ i ih =>
      rw [pow_succ',mul_assoc,ofReal_mul]
      exact ih.contract hq hr hn'
  have hh := (hp k).nat m
  rw [nsmul_eq_mul,← ofReal_natCast,← ofReal_mul,← mul_assoc,he] at hh
  simpa using hh

end Ngon.Six.Transport
