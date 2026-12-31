import CentredCount
import MotionCost

/-!
# Comparing the six motions with their centred copies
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

def anchor (b : ℝ) (U : Set ℂ) := moves b (false,0) '' U

def drift (b : ℝ) (i : Slots) :=
  Views.mirror i.1 (advance (delta b) i.2.val 0)

variable {b : ℝ} {U : Set ℂ} {M : ℕ}

theorem drift_bound (hb : 0 < b) (i : Slots) :
    ‖drift b i‖ ≤ (i.2.val:ℝ) * delta b := by
  have hh := advance_bound (delta b) i.2.val 0
  rw [mul_zero,dist_zero_right,abs_of_pos (by linarith [delta_lower hb])] at hh
  obtain ⟨s,k⟩ := i
  cases s
  · exact hh
  · change ‖conj (advance (delta b) k.val 0)‖ ≤ _
    rw [norm_conj]
    exact hh

theorem drift_at (b : ℝ) (i : Slots) (x : ℂ) :
    moves b i x = tile (i.1,digit i.2) (moves b (false,0) x) + drift b i := by
  obtain ⟨s,k⟩ := i
  have he : advance (delta b) k.val (x-O) =
      D^k.val * (x-O) + advance (delta b) k.val 0 := by
    rw [advance_formula,advance_formula,mul_zero,zero_add]
  have ht := slot_at b s k (x-O)
  have hw := (first_three b (x-O)).1
  rw [sub_add_cancel,he] at ht
  rw [sub_add_cancel] at hw
  rw [hw,ht]
  change _ = tile (s,digit k) _ + Views.mirror s (advance (delta b) k.val 0)
  rw [tile_at]
  cases s
  · rfl
  · exact map_add (starRingEnd ℂ) _ _

theorem drift_image (b : ℝ) (U : Set ℂ) (i : Slots) :
    moves b i '' U = slide (drift b i) '' centred (anchor b U) i := by
  rw [centred,anchor,image_image,image_image]
  exact congrArg (fun f => f '' U) (funext (drift_at b i))

theorem undrift_image (b : ℝ) (U : Set ℂ) (i : Slots) :
    centred (anchor b U) i = slide (-drift b i) '' (moves b i '' U) := by
  rw [drift_image,slide,slide,image_image]
  simp only [IsometryEquiv.addRight_apply,add_neg_cancel_right,image_id']

theorem Ordinary.centred_in (h : Ordinary (moves b) U) (i : Slots) :
    centred (anchor b U) i ⊆ P := by
  rintro _ ⟨z,hz,rfl⟩
  have hz' := h.inside (false,0) hz
  rw [tile_at]
  split
  · exact mirrored.mpr (rotate hz' _)
  · exact rotate hz' _

def discrepancy (b : ℝ) (U : Set ℂ) (i : Slots) :=
  (centred (anchor b U) i \ moves b i '' U) ∪
    (moves b i '' U \ centred (anchor b U) i) ∪ frontier (moves b i '' U)

theorem Ordinary.disc_in (h : Ordinary (moves b) U) (i : Slots) :
    discrepancy b U i ⊆ P := by
  have hh : frontier (moves b i '' U) ⊆ P :=
    frontier_subset_closure.trans (closure_minimal (h.inside i) compact_P.isClosed)
  exact union_subset (union_subset (sdiff_subset.trans (h.centred_in i))
    (sdiff_subset.trans (h.inside i))) hh

theorem Ordinary.disc_cost (h : Ordinary (moves b) U) (hc : Patches M U)
    (hb : 0 < b) (i : Slots) :
    area (discrepancy b U i) ≤ 4*M*(i.2.val:ℝ)*delta b := by
  have h₁ := ((hc.push (moves b (false,0))).push (tile (i.1,digit i.2))).cost
    (h.centred_in i) (drift b i)
  have h₂ := (hc.push (moves b i)).cost (h.inside i) (-drift b i)
  change area (vacated (centred (anchor b U) i) (drift b i)) ≤ _ at h₁
  rw [vacated,← drift_image] at h₁
  rw [vacated,← undrift_image,norm_neg] at h₂
  rw [discrepancy]
  refine (area_union_le _ _).trans ?_
  rw [area_zero (region_null (h.polygonal.image _)),add_zero]
  refine (area_union_le _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_left (drift_bound hb i) (Nat.cast_nonneg (α := ℝ) M)]

end Ngon.Six.Seven
