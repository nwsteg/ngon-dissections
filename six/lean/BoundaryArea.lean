import PackGap

/-!
# Boundaries of Boolean polygonal sets have area zero

This lets us use inequalities with unrestricted tie conventions and
then take interiors or closed polygonal representatives.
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
open OddFour (Rule Form)

variable {U V : Set ℂ} {f : ℂ → ℝ}

theorem mix_form (h : Form f) (x y : ℂ) {u v : ℝ} (he : u+v=1) :
    f (u • x + v • y) = u * f x + v * f y := by
  obtain ⟨a,b,c,hh⟩ := h
  simp only [hh,real_smul,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  linear_combination -c * he

theorem convex_gt (h : Form f) : Convex ℝ {z | 0 < f z} := by
  intro x hx y hy u v hu hv he
  change 0 < f x at hx
  change 0 < f y at hy
  change 0 < f _
  rw [mix_form h _ _ he]
  rcases hu.eq_or_lt with rfl|hu
  · rw [zero_add] at he
    simpa [he] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos hu hx) (mul_nonneg hv hy.le)

theorem rule_area {p : ℂ → Prop} (h : Rule p) :
    MeasurableSet {x | p x} ∧ volume (frontier {x | p x}) = 0 := by
  induction h with
  | @lt f hf =>
    have hc : Continuous f := by
      obtain ⟨a,b,c,h⟩ := hf
      rw [funext h]
      fun_prop
    exact ⟨(isOpen_lt continuous_const hc).measurableSet,
      (convex_gt hf).addHaar_frontier volume⟩
  | @neg p _ ih =>
    change MeasurableSet {x | p x}ᶜ ∧ volume (frontier {x | p x}ᶜ) = 0
    rw [frontier_compl]
    exact ⟨ih.1.compl,ih.2⟩
  | @both p q _ _ ih ig =>
    refine ⟨ih.1.inter ig.1,measure_mono_null (frontier_inter_subset _ _) ?_⟩
    exact measure_union_null (measure_mono_null inter_subset_left ih.2)
      (measure_mono_null inter_subset_right ig.2)

theorem cut_meas (h : Cut U) : MeasurableSet U := (rule_area h).1
theorem cut_null (h : Cut U) : volume (frontier U) = 0 := (rule_area h).2

theorem cut_iUnion {ι : Type*} [Finite ι] {V : ι → Set ℂ} (h : ∀ i, Cut (V i)) :
    Cut (⋃ i, V i) := by
  have hp := Rule.some_index (p := fun i x => x ∈ V i) h
  exact hp.congr fun _ => mem_iUnion.symm

theorem interior_area (h : volume (frontier U) = 0) (hs : U ⊆ P) :
    area (interior U) = area U := by
  refine le_antisymm (area_mono_P interior_subset hs) ?_
  have hc := closure_minimal hs compact_P.isClosed
  have hw := (area_mono_P (subset_closure (s := U)) hc)
  rw [closure_eq_interior_union_frontier] at hw
  have hy := hw.trans (area_union_le _ _)
  rwa [area_zero h,add_zero] at hy

theorem closure_area (h : volume (frontier U) = 0) (hs : U ⊆ P) :
    area (closure U) = area U := by
  refine le_antisymm ?_ (area_mono_P subset_closure (closure_minimal hs compact_P.isClosed))
  rw [closure_eq_self_union_frontier]
  have hy := area_union_le U (frontier U)
  rwa [area_zero h,add_zero] at hy

theorem interior_nonempty (h : volume (frontier U) = 0) (hs : U ⊆ P)
    (hp : 0 < area U) : (interior U).Nonempty := by
  rw [← interior_area h hs] at hp
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at hp
  simp [area] at hp

theorem dense_incl (h : ∀ᶠ z in residual ℂ, z ∈ U → z ∈ V) : interior U ⊆ closure V := by
  intro x hx
  refine mem_closure_iff.mpr fun W hw hW => ?_
  obtain ⟨z,hz,hz'⟩ := (dense_of_mem_residual h).exists_mem_open (hw.inter isOpen_interior)
    ⟨x,hW,hx⟩
  exact ⟨z,hz'.1,hz (interior_subset hz'.2)⟩

theorem area_of_dense (h : ∀ᶠ z in residual ℂ, z ∈ U → z ∈ V)
    (hu : volume (frontier U) = 0) (hv : volume (frontier V) = 0) (hs : U ⊆ P) (ht : V ⊆ P) :
    area U ≤ area V := by
  rw [← interior_area hu hs,← closure_area hv ht]
  exact area_mono_P (dense_incl h) (closure_minimal ht compact_P.isClosed)

end Ngon.Six.Seven
