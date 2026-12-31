import GroupedPack

/-!
# Closed polygons for Boolean cuts

Keep the closure of the interior. This removes lower-dimensional
debris. It commutes with finite unions of Boolean cuts and rigid
motions, which will also let us bound the number of convex patches.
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

def trim (U : Set ℂ) := closure (interior U)

variable {U V K : Set ℂ}

theorem regular_trim (U : Set ℂ) : trim (trim U) = trim U := by
  refine Subset.antisymm (closure_minimal interior_subset isClosed_closure) ?_
  exact closure_mono (interior_maximal subset_closure isOpen_interior)

theorem trim_sub : trim U ⊆ closure U := closure_mono interior_subset

theorem trim_image (g : Iso) (U : Set ℂ) : g '' trim U = trim (g '' U) := by
  have he : g '' closure (interior U) = closure (g '' interior U) :=
    g.toHomeomorph.image_closure _
  rw [trim,he,iso_int]
  rfl

theorem generic_trim (h : Cut U) : ∀ᶠ z in residual ℂ, z ∈ trim U ↔ z ∈ U := by
  have hd : Dense (frontier U)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra he
    exact (isOpen_interior.measure_pos volume (ne_empty_iff_nonempty.mp he)).ne'
      (measure_mono_null interior_subset (cut_null h))
  refine eventually_residual.mpr ⟨_,isClosed_frontier.isOpen_compl.isGδ,hd,?_⟩
  intro z hz
  have hh : z ∈ closure U → z ∈ interior U := fun h => by
    by_contra hn
    exact hz ⟨h,hn⟩
  exact ⟨fun h => interior_subset (hh (trim_sub h)),
    fun h => subset_closure (hh (subset_closure h))⟩

theorem trim_congr (hu : trim U = U) (hv : trim V = V)
    (h : ∀ᶠ z in residual ℂ, z ∈ U ↔ z ∈ V) : U = V := by
  have hcu : IsClosed U := hu ▸ (isClosed_closure : IsClosed (trim U))
  have hcv : IsClosed V := hv ▸ (isClosed_closure : IsClosed (trim V))
  have huv := dense_incl (h.mono fun _ hz => hz.mp)
  have hvu := dense_incl (h.mono fun _ hz => hz.mpr)
  rw [hcv.closure_eq] at huv
  rw [hcu.closure_eq] at hvu
  apply Subset.antisymm
  · calc
      U = trim U := hu.symm
      _ ⊆ V := closure_minimal huv hcv
  · calc
      V = trim V := hv.symm
      _ ⊆ U := closure_minimal hvu hcu

theorem trim_union {ι : Type*} [Finite ι] {V : ι → Set ℂ} (h : ∀ i, Cut (V i)) :
    trim (⋃ i, V i) = ⋃ i, trim (V i) := by
  have hm : trim (⋃ i, trim (V i)) = ⋃ i, trim (V i) := by
    refine Subset.antisymm (closure_minimal interior_subset
      (isClosed_iUnion_of_finite (fun _ => isClosed_closure))) (iUnion_subset fun i => ?_)
    calc
      _ = trim (trim (V i)) := (regular_trim _).symm
      _ ⊆ _ := closure_mono (interior_mono (subset_iUnion (fun i => trim (V i)) i))
  refine trim_congr (regular_trim _) hm ?_
  have hh : ∀ᶠ z in residual ℂ, ∀ i, z ∈ trim (V i) ↔ z ∈ V i :=
    eventually_all.mpr fun i => generic_trim (h i)
  filter_upwards [generic_trim (cut_iUnion h),hh] with z hz hi
  simp only [hz,mem_iUnion,hi]

theorem trim_region (hc : Cut U) (hk : IsCompact K) (hs : U ⊆ K)
    (hne : (interior U).Nonempty) : Region (trim U) := by
  have hh : ¬ ∀ᶠ z in residual ℂ, z ∉ U := by
    intro h
    obtain ⟨z,hz,hz'⟩ := (dense_of_mem_residual h).exists_mem_open isOpen_interior hne
    exact hz (interior_subset hz')
  have hb : ∀ᶠ z in residual ℂ, z ∈ U → complexToPlane z ∈ complexToPlane '' K :=
    Eventually.of_forall fun z hz => ⟨z,hs hz,rfl⟩
  obtain ⟨Q,hq,he⟩ := OddFour.polygonize Views.dense_tests Views.avoids
    (hk.image complexToPlane.continuous) hc hb hh
  have hr := (show RegThree.Polygonal Q from hq).transfer.1
  have hw : trim U = coords '' Q := by
    refine trim_congr (regular_trim _) hr.regular ?_
    filter_upwards [generic_trim hc,he] with z hz he'
    rw [hz,Views.coord_mem,he']
  rw [hw]
  exact hr

theorem area_trim (hc : Cut U) (hs : U ⊆ P) : area (trim U) = area U := by
  rw [trim,closure_area (measure_mono_null frontier_interior_subset (cut_null hc))
    (interior_subset.trans hs),interior_area (cut_null hc) hs]

end Ngon.Six.Seven
