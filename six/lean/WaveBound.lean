import ConstWave

/-!
# The product cannot stay small everywhere

All n factors peak at once somewhere. Away from a prescribed arc
one factor is bounded independently of N. This loses one power
of N relative to the constant term.
-/
noncomputable section
namespace Ngon.Six.Frequencies
open Set Complex
open Transport (circle circle_norm circle_add circle_zero circle_neg)
open scoped ComplexConjugate Classical

variable {n N : ℕ} {δ : ℝ}

def upper (n N : ℕ) (δ : ℝ) :=
  (2/δ)^(n+1) * ((N:ℝ)^n * ((n+1)*N))^(n-1)

theorem peak_away (w : Fin n → ℂ) (t : Fin n → ℝ) (x : ℂ) (hN : 0 < N)
    (hp : 0 < δ) (j : Fin n) (hj : δ ≤ ‖circle ((w j*x).re-t j) - 1‖) :
    ‖net w t N x‖ ≤ upper n N δ := by
  rw [net,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [upper]
  refine mul_le_mul (peak_small n N _ hp hj) ?_ (by positivity) (by positivity)
  have he := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
    (fun _ _ => norm_nonneg _)
    (fun i _ => peak_norm n N ((w i*x).re-t i) hN)
  rwa [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at he

theorem upper_lt (hn : 0 < n) (hN : 0 < N)
    (h : (2/δ)^(n+1) * ((n:ℝ)+1)^(n-1) < N) :
    upper n N δ < ((N:ℝ)^n)^n := by
  have h₀ : (0:ℝ) < N := by exact_mod_cast hN
  have he : upper n N δ = ((2/δ)^(n+1) * ((n:ℝ)+1)^(n-1)) *
      ((N:ℝ)^n)^(n-1) * (N:ℝ)^(n-1) := by
    rw [upper,mul_pow,mul_pow]
    ring
  rw [he]
  calc
    _ < (N:ℝ) * ((N:ℝ)^n)^(n-1) * (N:ℝ)^(n-1) := by gcongr
    _ = _ := by
      have ha : n-1+1 = n := by omega
      conv_rhs => arg 2; rw [← ha]
      rw [pow_succ]
      have hh : (N:ℝ)^(n-1) * N = (N:ℝ)^n := by rw [← pow_succ,ha]
      linear_combination ((N:ℝ)^n)^(n-1) * hh

theorem phase_fit {w : Fin n → ℂ} (hw : Free w) (t : Fin n → ℝ) (hp : 0 < δ) :
    ∃ x : ℂ, ∀ j, ‖circle ((w j*x).re-t j) - 1‖ < δ := by
  by_cases hn : 0 < n
  · obtain ⟨N,hN⟩ := exists_nat_gt ((2/δ)^(n+1) * ((n:ℝ)+1)^(n-1))
    have hi : 0 < N := by
      have he : (0:ℝ) < N := lt_trans (by positivity) hN
      exact_mod_cast he
    by_contra! h
    apply (upper_lt hn hi hN).not_ge
    apply has_peak hw t
    intro x
    obtain ⟨j,hj⟩ := h x
    exact peak_away w t x hi hp j hj
  · exact ⟨0,fun j => (hn (Nat.zero_lt_of_lt j.isLt)).elim⟩

end Ngon.Six.Frequencies
