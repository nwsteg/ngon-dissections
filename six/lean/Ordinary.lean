import Trim

/-!
# Ordinary pieces are finite unions of closed, thick convex polygons

Interiors of different copies are disjoint. All images, including
their boundaries, are contained in the heptagon.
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

open Views (Slots)

structure Ordinary (g : Slots → Iso) (U : Set ℂ) : Prop where
  polygonal : Region U
  thick : (interior U).Nonempty
  inside : ∀ i, g i '' U ⊆ P
  separate : Pairwise (fun i j => Disjoint (interior (g i '' U)) (interior (g j '' U)))

variable {U : Set ℂ} {g : Slots → Iso} {b : ℝ}

theorem region_null (h : Region U) : volume (frontier U) = 0 := by
  obtain ⟨S,hS,hc,rfl⟩ := h
  rw [sUnion_eq_biUnion]
  refine measure_mono_null (hS.frontier_biUnion_subset (fun s => s)) ?_
  exact (measure_biUnion_null_iff hS.countable).mpr (fun s hs => (hc s hs).body.convex.addHaar_frontier volume)

theorem Ordinary.interiors (h : Ordinary g U) : Pack g (interior U) := by
  refine ⟨isOpen_interior.measurableSet,
    fun i => (image_mono interior_subset).trans (h.inside i),?_⟩
  intro i j hne
  rw [iso_int,iso_int]
  exact h.separate hne

theorem Ordinary.size (h : Ordinary g U) :
    area (interior U) = area U := by
  let i : Slots := (false,0)
  rw [← iso_area (g i) isOpen_interior.measurableSet,
    ← iso_area (g i) h.polygonal.closed.measurableSet,iso_int]
  exact interior_area (region_null (h.polygonal.image _)) (h.inside _)

theorem Ordinary.fixed_bound (h : Ordinary (moves b) U) (hb : Transport.Tight.tiny b) :
    6 * area U + b/50 < area P := by
  rw [← h.size]
  exact h.interiors.fixed_bound hb

theorem Pack.inside_trim (h : Pack g U) (i : Slots) :
    g i '' trim U ⊆ P := by
  rw [trim_image]
  exact trim_sub.trans (closure_minimal (h.inside i) compact_P.isClosed)

theorem Pack.trimmed_area (h : Pack g U) (hc : Cut U) : area (trim U) = area U := by
  let i : Slots := (false,0)
  rw [← iso_area (U := trim U) (g i) isClosed_closure.measurableSet,
    ← iso_area (g i) h.measurable,trim_image]
  exact area_trim (Transport.Tight.cut_image hc (g i)) (h.inside i)

theorem Pack.ordinary (h : Pack g U) (hc : Cut U) (hp : 0 < area U) :
    Ordinary g (trim U) := by
  let k : Slots := (false,0)
  have he : (interior U).Nonempty := by
    have hw := interior_nonempty (cut_null (Transport.Tight.cut_image hc (g k)))
      (h.inside k) (by rw [iso_area _ h.measurable]; exact hp)
    rw [← iso_int] at hw
    exact image_nonempty.mp hw
  have hs : U ⊆ (g k).symm '' P := fun z hz =>
    ⟨_,h.inside k ⟨z,hz,rfl⟩,(g k).symm_apply_apply z⟩
  refine ⟨trim_region hc (compact_P.image (g k).symm.continuous) hs he,
    he.mono (interior_maximal subset_closure isOpen_interior), h.inside_trim,?_⟩
  intro i j hne
  rw [trim_image,trim_image]
  by_contra hd
  have ha := ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr hd)
  have hx := (generic_trim (Transport.Tight.cut_image hc (g i))).and
    (generic_trim (Transport.Tight.cut_image hc (g j)))
  obtain ⟨z,hz,hzi,hzj⟩ := (dense_of_mem_residual hx).exists_mem_open
    (isOpen_interior.inter isOpen_interior) ha
  exact disjoint_left.mp (h.separate hne) (hz.1.mp (interior_subset hzi))
    (hz.2.mp (interior_subset hzj))

end Ngon.Six.Seven
