import Inward

/-!
# A finite averaging argument

Every nonconstant plane wave can be cancelled by averaging two
translates. Consequently a pointwise norm bound on a finite sum
also bounds its constant term. No integration or limit is needed.
-/
noncomputable section
namespace Ngon.Six.Frequencies
open Set Complex
open Transport (circle circle_norm circle_add circle_zero circle_neg)
open scoped ComplexConjugate Classical

def tone (w x : ℂ) := circle ((w*x).re)

theorem tone_zero (x : ℂ) : tone 0 x = 1 := by rw [tone,zero_mul,zero_re,circle_zero]

theorem tone_add (w x y : ℂ) : tone w (x+y) = tone w x * tone w y := by
  rw [tone,tone,tone,mul_add,add_re,circle_add]

theorem tone_flip {w : ℂ} (hw : w ≠ 0) : ∃ u, tone w u = -1 := by
  refine ⟨(Real.pi:ℂ) / w,?_⟩
  rw [tone,mul_div_cancel₀ _ hw,ofReal_re,circle,Complex.exp_pi_mul_I]

theorem average {x y : ℂ} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(x+y)/2‖ ≤ B := by
  rw [norm_div,norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith [norm_add_le x y]

variable {ι : Type*} {B : ℝ}

theorem mean_le (w a : ι → ℂ) (s : Finset ι)
    (h : ∀ x, ‖∑ i ∈ s, a i * tone (w i) x‖ ≤ B) :
    ‖∑ i ∈ s, if w i = 0 then a i else 0‖ ≤ B := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases he : ∀ i ∈ s, w i = 0
    · have hh := h 0
      convert hh using 2
      exact Finset.sum_congr rfl (fun i hi => by simp [he i hi,tone_zero])
    push Not at he
    obtain ⟨j,hj,hj'⟩ := he
    obtain ⟨u,hu⟩ := tone_flip hj'
    let b := fun i => (a i + a i * tone (w i) u)/2
    have hb : b j = 0 := by simp [b,hu]
    have hv (x : ℂ) : ‖∑ i ∈ s.erase j, b i * tone (w i) x‖ ≤ B := by
      have hf : ∑ i ∈ s.erase j, b i * tone (w i) x =
          ((∑ i ∈ s, a i * tone (w i) x) + ∑ i ∈ s, a i * tone (w i) (u+x))/2 := by
        have hm := Finset.sum_erase_add s (fun i => b i * tone (w i) x) hj
        rw [hb,zero_mul,add_zero] at hm
        rw [hm,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by rw [tone_add]; unfold b; ring)
      rw [hf]
      exact average (h _) (h _)
    have eq : (∑ i ∈ s, if w i = 0 then a i else 0) =
        ∑ i ∈ s.erase j, if w i = 0 then b i else 0 := by
      rw [← Finset.sum_erase_add _ _ hj,ite_eq_right hj',add_zero]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : w i = 0
      · simp [hi,b,tone_zero]
      · simp [hi]
    rw [eq]
    exact ih (s.erase j) (Finset.erase_ssubset hj) b hv

end Ngon.Six.Frequencies
