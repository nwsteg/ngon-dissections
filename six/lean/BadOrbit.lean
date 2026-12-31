import Drift

/-!
# Every rotation orbit has a hole or a change in membership

We include all polygon boundaries among the bad points. This costs
no area, and makes the argument valid at every point.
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
open Transport (ink)
open Transport.Tight (O tiny)
open Views (Slots)

def bad (b : ℝ) (U : Set ℂ) :=
  (P \ occupied (moves b) (interior U)) ∪ ⋃ i, discrepancy b U i

variable {U : Set ℂ} {b : ℝ} {x : ℂ} {M : ℕ}

theorem Ordinary.bad_in (h : Ordinary (moves b) U) : bad b U ⊆ P :=
  union_subset sdiff_subset (iUnion_subset h.disc_in)

theorem Ordinary.bad_meas (h : Ordinary (moves b) U) : MeasurableSet (bad b U) := by
  refine (meas_P.diff h.interiors.meas).union (MeasurableSet.iUnion ?_)
  intro i
  have hm := iso_measurable (moves b i) h.polygonal.closed.measurableSet
  have hn : MeasurableSet (centred (anchor b U) i) :=
    iso_measurable _ (iso_measurable _ h.polygonal.closed.measurableSet)
  exact ((hn.diff hm).union (hm.diff hn)).union isClosed_frontier.measurableSet

theorem Ordinary.good_count (h : Ordinary (moves b) U) (hx : x ∈ P) (hh : x ∉ bad b U) :
    (∑ i, ink (centred (anchor b U) i) x) = 1 := by
  have ha : x ∈ occupied (moves b) (interior U) := by
    by_contra hn
    exact hh (Or.inl ⟨hx,hn⟩)
  have he (i : Slots) : x ∈ centred (anchor b U) i ↔ x ∈ moves b i '' interior U := by
    have hn : x ∉ discrepancy b U i := fun hw => hh (Or.inr (mem_iUnion.mpr ⟨i,hw⟩))
    rw [iso_int]
    constructor
    · intro hc
      have hr : x ∈ moves b i '' U := by
        by_contra ho
        exact hn (Or.inl (Or.inl ⟨hc,ho⟩))
      by_contra ho
      exact hn (Or.inr ⟨subset_closure hr,ho⟩)
    · intro hr
      by_contra ho
      exact hn (Or.inl (Or.inr ⟨interior_subset hr,ho⟩))
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left ((he i).mpr hi)
  · intro j _ hne
    exact ite_eq_right (fun hj => disjoint_left.mp (h.interiors.separate hne) ((he j).mp hj) hi)
  · simp

theorem Ordinary.bad_covers (h : Ordinary (moves b) U) :
    P ⊆ ⋃ i, (wind i).symm '' bad b U := by
  intro x hx
  by_contra hn
  apply cannot_centre (anchor b U) x
  intro j
  have hw : wind j x ∈ P := by rw [wind_at]; exact rotate hx _
  exact h.good_count hw fun hh => hn
    (mem_iUnion.mpr ⟨j,_,hh,(wind j).symm_apply_apply _⟩)

theorem Ordinary.bad_lower (h : Ordinary (moves b) U) : area P ≤ 7 * area (bad b U) := by
  have he : (⋃ i, (wind i).symm '' bad b U) ⊆ P := by
    refine iUnion_subset ?_
    rintro i _ ⟨y,hy,rfl⟩
    rw [rewind,wind_at]
    exact rotate (h.bad_in hy) _
  refine (area_mono_P h.bad_covers he).trans ?_
  refine (measureReal_iUnion_fintype_le (μ := volume) (fun i => (wind i).symm '' bad b U)).trans ?_
  change ∑ i, area ((wind i).symm '' bad b U) ≤ _
  simp only [fun i => iso_area (wind i).symm h.bad_meas,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,le_refl]

theorem Ordinary.bad_upper (h : Ordinary (moves b) U) (hc : Patches M U) (hb : 0 < b) :
    area (bad b U) ≤ deficit U + 24 * M * delta b := by
  rw [bad]
  refine (area_union_le _ _).trans ?_
  rw [h.interiors.gap,Views.slots_card,h.size,Nat.cast_ofNat]
  apply add_le_add_right
  refine (measureReal_iUnion_fintype_le (μ := volume) (discrepancy b U)).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h.disc_cost hc hb i)).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three]
  norm_num
  linarith

theorem Ordinary.budget (h : Ordinary (moves b) U) (hc : Patches M U) (hb : 0 < b) :
    area P/7 ≤ deficit U + 24 * M * delta b := by
  linarith [h.bad_lower,h.bad_upper hc hb]

theorem Ordinary.lower (h : Ordinary (moves b) U) (hc : Patches M U) (hb : tiny b) :
    area P / (7 * (1 + 960 * M)) ≤ deficit U := by
  have hl := h.interiors.loss (bounds hb).1 (small_delta hb)
  rw [h.interiors.gap,Views.slots_card,h.size,Nat.cast_ofNat] at hl
  have he : delta b ≤ 40 * deficit U := by unfold deficit; linarith
  rw [div_le_iff₀ (by positivity)]
  linarith [h.budget hc hb.1,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) M)]

end Ngon.Six.Seven
