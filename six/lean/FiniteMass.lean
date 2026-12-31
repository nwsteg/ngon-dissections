import Mathlib.Analysis.Complex.Basic
import PairData

/-!
# Finite endpoint masses

The monomials of a group-ring vector can be represented by a list of
positions and a coefficient for each row and position. We need only a
finite initial sequence of moments, not a formal Laurent series.
-/

noncomputable section
namespace Ngon.Six.Mass
open Finset

variable {K J : Type*} [Field K]

/-- A nonzero combination of evaluations on distinct points has some
nonzero moment. Eliminate one support point by a linear factor. -/
theorem detect_on (s : Finset J) {p : J → K} (hp : Function.Injective p)
    (w : J → K) (hw : ∀ n : ℕ, ∑ j ∈ s, w j * p j ^ n = 0) :
    ∀ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    intro i hi
    by_cases he : ∀ j ∈ s, j = i
    · have h := hw 0
      rw [sum_eq_single_of_mem i hi (fun j hj hne => (hne (he j hj)).elim)] at h
      simpa using h
    push Not at he
    obtain ⟨j, hj, hji⟩ := he
    let w' := fun k => w k * (p k - p j)
    have h' (n : ℕ) : ∑ k ∈ s.erase j, w' k * p k ^ n = 0 := by
      have he := Finset.sum_erase_add s (fun k => w' k * p k ^ n) hj
      rw [show w' j * p j ^ n = 0 by simp [w'], add_zero] at he
      rw [he]
      calc
        _ = (∑ k ∈ s, w k * p k ^ (n+1)) - p j * ∑ k ∈ s, w k * p k ^ n := by
          rw [mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro k _
          dsimp only [w']
          ring
        _ = 0 := by rw [hw, hw, mul_zero, sub_zero]
    have hi' := ih (s.erase j) (erase_ssubset hj) w' h' i (mem_erase.mpr ⟨hji.symm,hi⟩)
    exact (mul_eq_zero.mp hi').resolve_right (sub_ne_zero.mpr (hp.ne hji.symm))

theorem detect [Fintype J] {p : J → K} (hp : Function.Injective p) {w : J → K}
    {i : J} (hi : w i ≠ 0) : ∃ n : ℕ, ∑ j, w j * p j ^ n ≠ 0 := by
  by_contra! h
  exact hi (detect_on univ hp w h i (mem_univ _))

section
/-- Divided monomial. The shift law has no binomial coefficients. -/
def mono (k : ℕ) (x : K) := x ^ k / (k.factorial : K)

@[simp] theorem mono_zero (x : K) : mono 0 x = 1 := by simp [mono]
@[simp] theorem mono_one (x : K) : mono 1 x = x := by simp [mono]

variable [CharZero K]

theorem fact_ne (k : ℕ) : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k

theorem mono_add (n : ℕ) (x y : K) :
    mono n (x + y) = ∑ i ∈ range (n+1), mono i x * mono (n-i) y := by
  unfold mono
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have h : (n.choose i : K) * (i.factorial : K) * ((n-i).factorial : K) =
      (n.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have h₀ := fact_ne (K := K) i
  have h₁ := fact_ne (K := K) (n-i)
  have h₂ := fact_ne (K := K) n
  field_simp
  linear_combination (x ^ i * y ^ (n-i)) * h

variable [Fintype J]

def moment (w p : J → K) (n : ℕ) := ∑ j, w j * mono n (p j)

theorem moment_ne {p : J → K} (hp : Function.Injective p) {w : J → K}
    {i : J} (hi : w i ≠ 0) : ∃ n : ℕ, moment w p n ≠ 0 := by
  obtain ⟨n,hn⟩ := detect hp hi
  refine ⟨n, ?_⟩
  simp only [moment, mono, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  exact mul_ne_zero hn (inv_ne_zero (fact_ne n))

/-- If all moments below m vanish, only k+1 terms survive after a shift. -/
theorem shift (w p : J → K) (m k : ℕ) (a : K) (h : ∀ r < m, moment w p r = 0) :
    (∑ j, w j * mono (m+k) (p j + a)) =
      ∑ i ∈ range (k+1), mono i a * moment w p (m+(k-i)) := by
  calc
    _ = ∑ i ∈ range (m+k+1), mono i a * moment w p (m+k-i) := by
      simp only [moment, mul_sum, add_comm (p _) a, mono_add]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ i ∈ range (k+1), mono i a * moment w p (m+k-i) := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i hi hi'
      simp only [mem_range] at hi hi'
      rw [h _ (by omega), mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [show m+k-i = m+(k-i) by omega]

end

end Ngon.Six.Mass
