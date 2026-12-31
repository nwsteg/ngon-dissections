import Sweep

/-!
# Area lost in moving a piece with a bounded convex decomposition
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

variable {U V : Set ℂ} {M : ℕ}

theorem slide_meas (hu : MeasurableSet U) (v : ℂ) : MeasurableSet (vacated U v) :=
  hu.diff (iso_measurable _ hu)

theorem sweep_bound (hc : Convex ℝ U) (hm : MeasurableSet U)
    (hu : U ⊆ P) (v : ℂ) (N : ℕ) :
    N * area (vacated U v) ≤ 4 + N * (2*‖v‖) := by
  let A := vacated U v
  have hh := slide_meas hm v
  have hv : volume A ≠ ⊤ := finite_sub (sdiff_subset.trans hu)
  let S := occupied (copies N v) A
  have he : area S = N * area A := by
    rw [area,show S = ⋃ i, copies N v i '' A from rfl,
      measureReal_iUnion_fintype (sweep_separate hc N v)
        (fun i => iso_measurable _ hh) (fun i => by rw [iso_volume _ hh]; exact hv)]
    change ∑ i, area (copies N v i '' vacated U v) = _
    simp only [fun i => iso_area (copies N v i) hh,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rfl
  have hs : MeasurableSet S := MeasurableSet.iUnion fun i => iso_measurable _ hh
  have hin : align v '' S ⊆ sweep_box v N := by
    rw [show S = ⋃ i, copies N v i '' A from rfl,image_iUnion]
    exact iUnion_subset (sweep_inside hu v N)
  have ha := area_le hin (box_finite _ _)
  rwa [iso_area _ hs,he,sweep_size] at ha

theorem convex_cost (hc : Convex ℝ U) (hm : MeasurableSet U) (hu : U ⊆ P) (v : ℂ) :
    area (vacated U v) ≤ 2*‖v‖ := by
  by_contra! h
  obtain ⟨N,hN⟩ := exists_nat_gt (4/(area (vacated U v)-2*‖v‖))
  have h₁ := (div_lt_iff₀ (sub_pos.mpr h)).mp hN
  linarith [sweep_bound hc hm hu v N]

theorem Patches.cost (h : Patches M U) (hu : U ⊆ P) (v : ℂ) :
    area (vacated U v) ≤ M * (2*‖v‖) := by
  obtain ⟨m,V,hn,hv,rfl⟩ := h
  have hi (i : Fin m) : V i ⊆ P := (subset_iUnion V i).trans hu
  let A := fun i => vacated (V i) v
  have he : vacated (⋃ i, V i) v ⊆ ⋃ i, A i := by
    rintro x ⟨hx,hh⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,fun h => hh (image_mono (subset_iUnion V i) h)⟩
  have h₀ : (⋃ i, A i) ⊆ P := iUnion_subset fun i => sdiff_subset.trans (hi i)
  refine (area_mono_P he h₀).trans ((measureReal_iUnion_fintype_le (μ := volume) A).trans ?_)
  have hh (i : Fin m) : area (A i) ≤ 2*‖v‖ :=
    convex_cost (hv i).2 (hv i).1.measurableSet (hi i) _
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end Ngon.Six.Seven
