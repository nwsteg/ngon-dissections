import Approach

/-!
# Translating a convex patch

The part vacated at one step packs disjointly along the translation
direction. A long rectangle containing them gives the
sharp width bound in the limit.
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

def slide (v : ℂ) := IsometryEquiv.addRight v

def vacated (U : Set ℂ) (v : ℂ) := U \ slide v '' U

def copies (N : ℕ) (v : ℂ) (i : Fin N) := slide ((i.val:ℝ) • v)

variable {U V : Set ℂ} {v x y : ℂ} {M N : ℕ}

theorem back_in (hc : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    {i j : ℕ} (hi : i < j) (he : x + (i:ℝ) • v = y + (j:ℝ) • v) :
    x ∈ slide v '' U := by
  let t := (j:ℝ) - i
  have ht : 1 ≤ t := by
    have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    unfold t
    linarith
  have ht' : 0 < t := by linarith
  have ha : t • v = x - y := by
    rw [show t = (j:ℝ)-i from rfl,sub_smul]
    have he' : x = y + (j:ℝ) • v - (i:ℝ) • v := eq_sub_iff_add_eq.mpr he
    rw [he']
    abel
  have hb : t⁻¹ • (x-y) = v := by rw [← ha,inv_smul_smul₀ ht'.ne']
  have hf := hc hx hy (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (inv_nonneg.mpr ht'.le)
    (sub_add_cancel 1 t⁻¹)
  refine ⟨_,hf,?_⟩
  rw [slide,IsometryEquiv.addRight_apply,sub_smul,one_smul,← hb,smul_sub]
  abel

theorem sweep_separate (hc : Convex ℝ U) (N : ℕ) (v : ℂ) :
    Pairwise (fun i j => Disjoint (copies N v i '' vacated U v)
      (copies N v j '' vacated U v)) := by
  apply disjoint_by_points
  intro i j x y hx hy he
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact (hx.2 (back_in hc hx.1 hy.1 h he)).elim
  · exact Fin.ext h
  · exact (hy.2 (back_in hc hy.1 hx.1 h he.symm)).elim

def align (v : ℂ) : Iso := Views.revolve 0 (-v.arg)

theorem align_at (v x : ℂ) : align v x = circle (-v.arg) * x := by
  change arc 0 _ _ = _
  rw [arc,zero_add,sub_zero]

theorem align_self (v : ℂ) : align v v = (‖v‖:ℂ) := by
  have he : (‖v‖:ℂ) * circle v.arg = v := Complex.norm_mul_exp_arg_mul_I _
  rw [align_at,mul_comm]
  calc
    _ = ((‖v‖:ℂ) * circle v.arg) * circle (-v.arg) := by rw [he]
    _ = _ := by rw [mul_assoc,← Transport.circle_add,add_neg_cancel,
      Transport.circle_zero,mul_one]

theorem align_add (v x : ℂ) (t : ℝ) :
    align v (x+t • v) = align v x + (↑(t*‖v‖:ℝ):ℂ) := by
  rw [align_at,align_at,real_smul,mul_add,mul_left_comm _ (t:ℂ),← align_at v v,align_self,ofReal_mul]

def sweep_box (v : ℂ) (N : ℕ) :=
  {z : ℂ | z.re ∈ Icc (-1) (1+N*‖v‖) ∧ z.im ∈ Icc (-1) 1}

theorem sweep_volume (v : ℂ) (N : ℕ) :
    volume (sweep_box v N) = volume (Icc (-1:ℝ) (1+N*‖v‖) ×ˢ Icc (-1:ℝ) 1) :=
  Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)

theorem box_finite (v : ℂ) (N : ℕ) : volume (sweep_box v N) ≠ ⊤ := by
  rw [sweep_volume]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem sweep_size (v : ℂ) (N : ℕ) : area (sweep_box v N) = 4 + N * (2*‖v‖) := by
  rw [area,measureReal_def,sweep_volume]
  change (volume.prod volume).real _ = _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (norm_nonneg v)] :
    (-1:ℝ) ≤ 1+N*‖v‖),Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  ring

theorem sweep_inside (hu : U ⊆ P) (v : ℂ) (N : ℕ) (i : Fin N) :
    align v '' (copies N v i '' vacated U v) ⊆ sweep_box v N := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hw : ‖align v x‖ ≤ 1 := by
    rw [align_at,norm_mul,Transport.circle_norm,one_mul]
    exact OddFour.body_size (hu hx.1)
  have h₁ := abs_le.mp ((abs_re_le_norm _).trans hw)
  have h₂ := abs_le.mp ((abs_im_le_norm _).trans hw)
  have hl : (i.val:ℝ) * ‖v‖ ≤ N * ‖v‖ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (norm_nonneg v)
  rw [copies,slide,IsometryEquiv.addRight_apply,align_add]
  simp only [sweep_box,mem_ofPred,add_re,add_im,ofReal_re,ofReal_im,add_zero,mem_Icc]
  exact ⟨⟨by linarith [show 0 ≤ (i.val:ℝ)*‖v‖ by positivity],by linarith⟩,h₂⟩

end Ngon.Six.Seven
