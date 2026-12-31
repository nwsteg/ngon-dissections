import BadOrbit

/-!
# The inverse complexity law

Every sufficiently large patch budget admits an ordinary packing at
the optimal order of loss, on motions that also give exact signed
covers. The lower bound holds uniformly over the small-centre family.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Filter
open Transport (Cut)
open Pentagon (complexToPlane)
open scoped Classical
open Views (Slots ExactPeriod SignedCount)
open Transport (Order Shift Supports seed)
open Transport.Tight (Data tiny)

variable {b : ℝ} {U : Set ℂ} {M : ℕ}

theorem inverse_lower (hb : tiny b) (h : Ordinary (moves b) U)
    (hc : Patches M U) (hm : 0 < M) :
    area P / 6727 ≤ M * deficit U := by
  have ht : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hl := h.lower hc hb
  rw [div_le_iff₀ (by positivity)] at hl
  have hp : 0 < deficit U := by unfold deficit; linarith [h.fixed_bound hb,hb.1]
  nlinarith

theorem inverse_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧ ∀ M ≥ K,
      ∃ b U, Witness b ∧ Ordinary (moves b) U ∧ Patches M U ∧ M * deficit U ≤ C := by
  obtain ⟨C,hC,N,hN,h⟩ := sequence
  refine ⟨896*C,by positivity,448*N,by omega,?_⟩
  intro M hM
  let m := M/448
  have hn : N ≤ m := by unfold m; omega
  obtain ⟨hw,U,hu,hc,_,hl⟩ := h m hn
  have hh : (M:ℝ) ≤ 896 * (m:ℝ) := by
    exact_mod_cast (show M ≤ 896*m by unfold m; omega)
  have hp : 0 < deficit U := by linarith [hw.loss U hu,hw.small.1]
  refine ⟨_,_,hw,hu,hc.mono (by unfold m; omega),?_⟩
  linarith [mul_le_mul_of_nonneg_right hh hp.le]

theorem sharp :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ, 0 < K ∧ ∀ M ≥ K,
      (∀ b U, tiny b → Ordinary (moves b) U → Patches M U → c / M ≤ deficit U) ∧
      ∃ b U, Witness b ∧ Ordinary (moves b) U ∧ Patches M U ∧ deficit U ≤ C / M := by
  obtain ⟨C,hC,K,hK,h⟩ := inverse_upper
  refine ⟨area P / 6727,C,div_pos positive_P (by norm_num),hC,K,hK,?_⟩
  intro M hM
  have h₀ := hK.trans_le hM
  have hi : (0:ℝ) < M := by exact_mod_cast h₀
  obtain ⟨b,U,hw,hu,hc,ha⟩ := h M hM
  refine ⟨?_,_,_,hw,hu,hc,?_⟩
  · intro b U hb h hc
    rw [div_le_iff₀ hi,mul_comm]
    exact inverse_lower hb h hc h₀
  · rwa [le_div_iff₀ hi,mul_comm]

end Ngon.Six.Seven
