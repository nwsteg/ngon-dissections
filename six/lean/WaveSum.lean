import FiniteMean

/-!
# Short geometric sums and one peaked trigonometric polynomial

Each factor has a large value near an integer phase and a bounded
value far from it. Its zero coefficient can be counted directly.
-/
noncomputable section
namespace Ngon.Six.Frequencies
open Set Complex
open Transport (circle circle_norm circle_add circle_zero circle_neg)
open scoped ComplexConjugate Classical

def geometric (N : ℕ) (t : ℝ) := ∑ j : Fin N, circle (j.val*t)

theorem wave_pow (j : ℕ) (t : ℝ) : circle (j*t) = circle t ^ j := by
  rw [circle,circle,ofReal_mul,ofReal_natCast,mul_assoc,Complex.exp_natCast_mul]

theorem wave_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    circle (∑ i ∈ s, f i) = ∏ i ∈ s, circle (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [circle_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,circle_add,ih]

theorem geometric_norm (N : ℕ) (t : ℝ) : ‖geometric N t‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp [circle_norm]

theorem geometric_small (N : ℕ) (t : ℝ) {δ : ℝ} (hp : 0 < δ) (ht : δ ≤ ‖circle t - 1‖) :
    ‖geometric N t‖ ≤ 2/δ := by
  have hh : geometric N t * (circle t-1) = circle t ^ N - 1 := by
    simp only [geometric,wave_pow,Fin.sum_univ_eq_sum_range (fun j => circle t ^ j)]
    exact geom_sum_mul _ _
  rw [le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
  rw [← norm_mul,hh]
  refine (norm_sub_le _ _).trans ?_
  norm_num [norm_pow,circle_norm]

abbrev Digit (n N : ℕ) := (Fin n → Fin N) × Fin (n*N+1)

def weight {n N : ℕ} (a : Digit n N) : ℤ :=
  ((∑ i, (a.1 i).val : ℕ):ℤ) - a.2.val

def peak (n N : ℕ) (t : ℝ) := (geometric N t)^n * geometric (n*N+1) (-t)

theorem peak_expand (n N : ℕ) (t : ℝ) :
    peak n N t = ∑ a : Digit n N, circle ((weight a:ℝ)*t) := by
  have he : geometric N t ^ n =
      ∑ f : Fin n → Fin N, circle ((↑(∑ i, (f i).val : ℕ):ℝ)*t) := by
    have hh := Fintype.prod_sum (ι := Fin n) (κ := fun _ => Fin N)
      (fun _ j => circle (j.val*t))
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
    rw [geometric,hh]
    refine Fintype.sum_congr _ _ (fun f => ?_)
    rw [Nat.cast_sum,Finset.sum_mul,wave_sum]
  rw [peak,he,Fintype.sum_prod_type,Finset.sum_mul]
  refine Fintype.sum_congr _ _ (fun f => ?_)
  rw [geometric,Finset.mul_sum]
  refine Fintype.sum_congr _ _ (fun j => ?_)
  rw [← circle_add,weight,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  dsimp
  ring_nf

theorem peak_norm (n N : ℕ) (t : ℝ) (hN : 0 < N) :
    ‖peak n N t‖ ≤ (N:ℝ)^n * ((n+1)*N) := by
  rw [peak,norm_mul,norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (geometric_norm N t) n)
    ((geometric_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
  push_cast
  linarith [Nat.one_le_cast (α := ℝ) |>.mpr hN]

theorem peak_small (n N : ℕ) (t : ℝ) {δ : ℝ} (hp : 0 < δ)
    (ht : δ ≤ ‖circle t - 1‖) : ‖peak n N t‖ ≤ (2/δ)^(n+1) := by
  have he : ‖circle (-t) - 1‖ = ‖circle t - 1‖ := by
    rw [circle_neg,← map_one (starRingEnd ℂ),← map_sub,norm_conj,map_one]
  rw [peak,norm_mul,norm_pow,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (geometric_small N t hp ht) _)
    (geometric_small _ _ hp (he.symm ▸ ht)) (norm_nonneg _) (by positivity)

end Ngon.Six.Frequencies
