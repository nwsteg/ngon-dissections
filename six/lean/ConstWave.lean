import WaveSum

/-!
# The constant term of the product

Independence rules out accidental constant terms. In each factor
the final digit must equal the sum of the preceding digits.
-/
noncomputable section
namespace Ngon.Six.Frequencies
open Set Complex
open Transport (circle circle_norm circle_add circle_zero circle_neg)
open scoped ComplexConjugate Classical

variable {n N : ℕ}

def Free (w : Fin n → ℂ) :=
  ∀ a : Fin n → ℤ, (∑ i, (a i:ℂ) * w i) = 0 → ∀ i, a i = 0

def freq (w : Fin n → ℂ) (f : Fin n → Digit n N) :=
  ∑ i, (weight (f i):ℂ) * w i

def coeff (t : Fin n → ℝ) (f : Fin n → Digit n N) :=
  circle (∑ i, (weight (f i):ℝ) * (-t i))

def net (w : Fin n → ℂ) (t : Fin n → ℝ) (N : ℕ) (x : ℂ) :=
  ∏ i, peak n N ((w i*x).re-t i)

theorem net_expand (w : Fin n → ℂ) (t : Fin n → ℝ) (N : ℕ) (x : ℂ) :
    net w t N x = ∑ f : Fin n → Digit n N, coeff t f * tone (freq w f) x := by
  simp only [net,peak_expand]
  rw [Fintype.prod_sum]
  apply Fintype.sum_congr
  intro f
  rw [← wave_sum,coeff,tone,← circle_add,freq,Finset.sum_mul,Complex.re_sum,
    ← Finset.sum_add_distrib]
  apply congrArg circle
  refine Fintype.sum_congr _ _ (fun i => ?_)
  rw [mul_assoc,show (weight (f i):ℂ) = (↑(weight (f i):ℝ):ℂ) by norm_cast,
    re_ofReal_mul]
  ring

theorem digit_count (n N : ℕ) :
    (∑ a : Digit n N, if weight a = 0 then (1:ℂ) else 0) = (N:ℂ)^n := by
  rw [Fintype.sum_prod_type]
  have he (f : Fin n → Fin N) : (∑ j : Fin (n*N+1),
      if weight (f,j) = 0 then (1:ℂ) else 0) = 1 := by
    have hl : (∑ i, (f i).val) ≤ n*N := by
      refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (f i).isLt.le)).trans ?_
      simp
    let j : Fin (n*N+1) := ⟨_,Nat.lt_succ_of_le hl⟩
    have hj : weight (f,j) = 0 := by simp [weight,j]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro k _ hk
      apply ite_eq_right
      intro h
      apply hk
      apply Fin.ext
      change k.val = ∑ i, (f i).val
      exact_mod_cast (sub_eq_zero.mp h).symm
    · simp
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_pow]

theorem const_term {w : Fin n → ℂ} (hw : Free w) (t : Fin n → ℝ) (N : ℕ) :
    (∑ f : Fin n → Digit n N, if freq w f = 0 then coeff t f else 0) =
      ((N:ℂ)^n)^n := by
  have he : (∏ _ : Fin n, ∑ a : Digit n N, if weight a = 0 then (1:ℂ) else 0) =
      ((N:ℂ)^n)^n := by rw [digit_count,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← he,Fintype.prod_sum]
  apply Fintype.sum_congr
  intro f
  by_cases hz : freq w f = 0
  · have h₀ := hw (fun i => weight (f i)) hz
    simp [hz,coeff,h₀,circle_zero]
  · have hn : ∃ i, weight (f i) ≠ 0 := by
      by_contra! he'
      simp [freq,he'] at hz
    obtain ⟨i,hi⟩ := hn
    rw [ite_eq_right hz,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

theorem has_peak {w : Fin n → ℂ} (hw : Free w) (t : Fin n → ℝ) (N : ℕ)
    {B : ℝ} (h : ∀ x, ‖net w t N x‖ ≤ B) : ((N:ℝ)^n)^n ≤ B := by
  have hh := mean_le (freq w) (coeff t) (Finset.univ : Finset (Fin n → Digit n N))
    (fun x => by rw [← net_expand]; exact h x)
  simpa only [const_term hw,norm_pow,Complex.norm_natCast] using hh

end Ngon.Six.Frequencies
