import PhaseApprox
import CoprimeFields

/-!
# Stripe offsets for a rotation of given order

A run of at most φ(n) consecutive powers has no integer relation.
Any common nonzero scale is allowed.
-/
noncomputable section
namespace Ngon.Six.Frequencies
open Set Complex
open Transport (circle circle_norm circle_add circle_zero circle_neg)
open scoped ComplexConjugate Classical

open Module Polynomial
variable {n m : ℕ} {D v : ℂ}

theorem free_powers (hn : 0 < n) (hr : IsPrimitiveRoot D n) (hm : m ≤ n.totient) :
    Free (fun i : Fin m => D ^ i.val) := by
  rw [← Fields.degree hn hr] at hm
  have hl : LinearIndependent ℚ (fun i : Fin m => D ^ i.val) :=
    (linearIndependent_pow (K := ℚ) D).comp (Fin.castLE hm) (Fin.castLE_injective hm)
  intro a ha i
  have hh := Fintype.linearIndependent_iff.mp hl (fun j => (a j:ℚ))
    (by simpa [Rat.smul_def] using ha) i
  exact_mod_cast hh

theorem Free.scale {w : Fin m → ℂ} (hw : Free w) (hv : v ≠ 0) :
    Free (fun i => w i * v) := by
  intro a ha
  refine hw a (mul_right_cancel₀ hv ?_)
  rwa [zero_mul,Finset.sum_mul,show (∑ i, (a i:ℂ) * w i * v) =
    ∑ i, (a i:ℂ) * (w i * v) by simp only [mul_assoc]]

theorem tune (hn : 0 < n) (hr : IsPrimitiveRoot D n) (hm : m ≤ n.totient)
    (hv : v ≠ 0) (t : Fin m → ℝ) {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) :
    ∃ x : ℂ, ∀ j : Fin m, ∃ a : ℤ,
      |((D⁻¹)^(j.val+1) * v * x).re - t j - q*a| < ε := by
  have hp := free_powers hn hr.inv hm
  have hi := hp.scale (mul_ne_zero (inv_ne_zero (hr.ne_zero hn.ne')) hv)
  obtain ⟨x,hx⟩ := approximate hi t hq he
  exact ⟨x,fun j => by rw [pow_succ,mul_assoc ((D⁻¹)^j.val) D⁻¹ v]; exact hx j⟩

end Ngon.Six.Frequencies
