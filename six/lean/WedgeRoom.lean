import HalfWedge

/-!
# Area and room inside a fundamental triangle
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
open Transport (Cut ink)
open OddFour (Flat)
open scoped Classical

theorem tile_disjoint (i j : Label) (hij : i ≠ j) :
    Disjoint (tile i '' interior W) (tile j '' interior W) := by
  have hw (k : Label) : tile k '' interior W = interior (tile k '' W) :=
    (tile k).toHomeomorph.image_interior _
  rw [hw,hw]
  by_contra hd
  have ha : (interior (tile i '' W) ∩ interior (tile j '' W)).Nonempty :=
    ne_empty_iff_nonempty.mp (fun he => hd (disjoint_iff_inter_eq_empty.mpr he))
  obtain ⟨z,hz,hi,hj⟩ := (dense_of_mem_residual tile_generic).exists_mem_open
    (isOpen_interior.inter isOpen_interior) ha
  have he : (∑ k, ink (tile k '' W) z) = ink P z := hz
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k => ink (tile k '' W) z) (Finset.subset_univ {i,j}) (by
      intro k _ _
      unfold ink
      split <;> norm_num)
  rw [he] at hh
  have hi' := interior_subset hi
  have hj' := interior_subset hj
  have hp := tile_in i hi'
  rw [Finset.sum_pair hij] at hh
  unfold ink at hh
  rw [ite_eq_left hi',ite_eq_left hj',ite_eq_left hp] at hh
  norm_num at hh

theorem wedge_size : area P ≤ 14 * area W := by
  let V := occupied tile W
  have hv : V ⊆ P := iUnion_subset tile_in
  have hc : Cut V := cut_iUnion fun i => Transport.Tight.cut_image wedge_cut (tile i)
  have hf : ∀ᶠ z in residual ℂ, z ∈ P → z ∈ V := by
    filter_upwards [tile_generic] with z hz
    intro hp
    by_contra hn
    have h₀ (i : Label) : z ∉ tile i '' W := fun h => hn (mem_iUnion.mpr ⟨i,h⟩)
    simp [ink,h₀,hp] at hz
  have he := area_of_dense hf ((OddFour.body_convex 7).addHaar_frontier volume)
    (cut_null hc) (Subset.rfl : P ⊆ P) hv
  refine he.trans ?_
  have hh := measureReal_iUnion_fintype_le (μ := volume) (fun i => tile i '' W)
  refine le_trans hh ?_
  change ∑ i, area (tile i '' W) ≤ _
  simp [fun i => iso_area (tile i) (cut_meas wedge_cut),Label]

theorem wedge_room : ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ball c r ⊆ interior W := by
  have ha : 0 < area W := by linarith [positive_P,wedge_size]
  obtain ⟨x,hx⟩ := interior_nonempty (cut_null wedge_cut) wedge_in ha
  exact ⟨x,isOpen_iff.mp isOpen_interior x hx⟩

def shrink (c : ℂ) (t : ℝ) := (fun z : ℂ => (1-t) • z + t • c) '' W

variable {c : ℂ} {r t : ℝ}

theorem shrink_cut (c : ℂ) (ht : t < 1) : Cut (shrink c t) := by
  let g := fun z : ℂ => (1-t)⁻¹ • (z-t • c)
  have he : shrink c t = g ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [mem_preimage,g,add_sub_cancel_right,inv_smul_smul₀ (sub_pos.mpr ht).ne'] using hx
    · intro hz
      exact ⟨g z,hz,by simp only [g,smul_inv_smul₀ (sub_pos.mpr ht).ne',sub_add_cancel]⟩
  rw [he]
  exact wedge_cut.pre ((Flat.id.sub (.const _)).smul _)

theorem shrink_size (c : ℂ) (t : ℝ) :
    area (shrink c t) = (1-t)^2 * area W := by
  have he : shrink c t =
      (IsometryEquiv.addRight (t • c)) '' ((1-t) • W) := by
    change _ = _ '' ((fun z : ℂ => (1-t) • z) '' W)
    rw [image_image]
    rfl
  have hm : MeasurableSet ((1-t) • W) := (cut_meas wedge_cut).const_smul₀ _
  rw [he,iso_area _ hm,scale_area]

theorem shrink_room (hr : ball c r ⊆ interior W) (ht : 0 < t) (ht' : t < 1)
    {x y : ℂ} (hx : x ∈ shrink c t) (hy : ‖y-x‖ < t*r) : y ∈ interior W := by
  obtain ⟨z,hz,rfl⟩ := hx
  let v := t⁻¹ • (y - ((1-t) • z + t • c))
  have hh : c+v ∈ ball c r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    unfold v
    rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,inv_mul_lt_iff₀ ht]
  have he := wedge_convex.combo_closure_interior_mem_interior (subset_closure hz)
    (hr hh) (sub_nonneg.mpr ht'.le) ht (sub_add_cancel _ _)
  unfold v at he
  rw [smul_add,smul_inv_smul₀ ht.ne',← add_assoc,add_sub_cancel] at he
  exact he

end Ngon.Six.Seven
