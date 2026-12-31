import StripArea

/-!
# Ordinary disjoint packings

Work first with measurable patches, with pointwise disjoint images.
For an ordinary polygonal piece take its interior. Taking closures
at the end changes no areas.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Views (Slots)
open scoped Classical

variable {ι : Type*}

def occupied (g : ι → Iso) (U : Set ℂ) := ⋃ i, (g i) '' U

structure Pack (g : ι → Iso) (U : Set ℂ) : Prop where
  measurable : MeasurableSet U
  inside : ∀ i, g i '' U ⊆ P
  separate : Pairwise (fun i j => Disjoint (g i '' U) (g j '' U))

def mark (U : Set ℂ) (x : ℂ) : ℝ := if x ∈ U then 1 else 0

variable {g : ι → Iso} {U V : Set ℂ}

theorem Pack.bounded (h : Pack g U) : occupied g U ⊆ P :=
  iUnion_subset h.inside

theorem Pack.only (h : Pack g U) {i j : ι} {p q : ℂ}
    (hp : p ∈ U) (hq : q ∈ U) (he : g i p = g j q) : i = j := by
  by_contra hne
  exact disjoint_left.mp (h.separate hne) ⟨p,hp,he⟩ ⟨q,hq,rfl⟩

theorem disjoint_by_points {g : ι → Iso}
    (h : ∀ i j p q, p ∈ U → q ∈ U → g i p = g j q → i = j) :
    Pairwise (fun i j => Disjoint (g i '' U) (g j '' U)) := by
  intro i j hne
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact hne (h _ _ _ _ hp hq he.symm)

section
variable [Fintype ι]

theorem Pack.meas (h : Pack g U) : MeasurableSet (occupied g U) :=
  MeasurableSet.iUnion (fun i => iso_measurable (g i) h.measurable)

theorem Pack.area_eq (h : Pack g U) :
    area (occupied g U) = Fintype.card ι * area U := by
  rw [area,occupied,measureReal_iUnion_fintype h.separate
    (fun i => iso_measurable (g i) h.measurable) (fun i => finite_sub (h.inside i))]
  change ∑ i, area (g i '' U) = _
  simp only [fun i => iso_area (g i) h.measurable,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem Pack.value (h : Pack g U) (x : ℂ) :
    ∑ i, mark U ((g i).symm x) = mark (occupied g U) x := by
  by_cases hx : x ∈ occupied g U
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [iso_image] at hi
    rw [Finset.sum_eq_single i]
    · simp [mark,hx,show (g i).symm x ∈ U from hi]
    · intro j _ hne
      have hj : (g j).symm x ∉ U := by
        intro hy
        exact hne (h.only (i := j) (j := i) hy hi
          (by rw [IsometryEquiv.apply_symm_apply,IsometryEquiv.apply_symm_apply]))
      simp [mark,hj]
    · simp
  · have hn (i : ι) : (g i).symm x ∉ U :=
      fun hi => hx (mem_iUnion.mpr ⟨i,_,hi,(g i).apply_symm_apply _⟩)
    simp [mark,hx,hn]

theorem Pack.gap (h : Pack g U) :
    area (P \ occupied g U) = area P - Fintype.card ι * area U := by
  rw [area_diff h.bounded h.meas finite_P,h.area_eq]

end

theorem Pack.subpack (h : Pack g U) (hv : MeasurableSet V) (hs : V ⊆ U) :
    Pack g V := by
  exact ⟨hv,fun i => (image_mono hs).trans (h.inside i),
    fun _ _ hne => (h.separate hne).mono (image_mono hs) (image_mono hs)⟩

theorem Pack.precompose (h : Pack g U) (s : Iso) :
    Pack (fun i => s.trans (g i)) (s.symm '' U) := by
  have he (i : ι) : (s.trans (g i)) '' (s.symm '' U) = g i '' U := by
    simp only [image_image,IsometryEquiv.trans_apply,IsometryEquiv.apply_symm_apply]
  refine ⟨iso_measurable _ h.measurable,fun i => ?_,?_⟩
  · rw [he]
    exact h.inside i
  · intro i j hne
    rw [he,he]
    exact h.separate hne

end Ngon.Six.Seven
