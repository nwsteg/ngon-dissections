import Host

/-!
# Giving the sector a buffer

The two rotations together displace any point from its centred
image by at most four times the distance of the centre from zero,
independent of the number of steps.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory
open RegThree (Iso Region)
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)
open Views (mirror revolve)
open Transport (circle primitive)

open OddFour (Flat)
open Seven (scale_area)

def inset (W : Set ℂ) (c : ℂ) (t : ℝ) := (fun z : ℂ => (1-t) • z + t • c) '' W

variable {n : ℕ} {W P : Set ℂ} {a u c : ℂ} {t s : ℝ}

theorem inset_cut (hc : Cut W) (c : ℂ) (ht : t < 1) : Cut (inset W c t) := by
  let g := fun z : ℂ => (1-t)⁻¹ • (z-t • c)
  have he : inset W c t = g ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [mem_preimage,g,add_sub_cancel_right,inv_smul_smul₀ (sub_pos.mpr ht).ne'] using hx
    · intro hz
      exact ⟨g z,hz,by simp only [g,smul_inv_smul₀ (sub_pos.mpr ht).ne',sub_add_cancel]⟩
  rw [he]
  exact hc.pre ((Flat.id.sub (.const _)).smul _)

theorem inset_size (hc : Cut W) (c : ℂ) (t : ℝ) :
    area (inset W c t) = (1-t)^2 * area W := by
  have he : inset W c t = (IsometryEquiv.addRight (t • c)) '' ((1-t) • W) := by
    change _ = _ '' ((fun z : ℂ => (1-t) • z) '' W)
    rw [image_image]
    rfl
  have hm : MeasurableSet ((1-t) • W) := (cut_meas hc).const_smul₀ _
  rw [he,iso_area _ hm,scale_area]

theorem inset_room (hw : Convex ℝ W) (hr : ball c s ⊆ interior W)
    (ht : 0 < t) (ht' : t < 1) {x y : ℂ} (hx : x ∈ inset W c t)
    (hy : dist y x < t*s) : y ∈ W := by
  obtain ⟨z,hz,rfl⟩ := hx
  let v := t⁻¹ • (y - ((1-t) • z + t • c))
  have hh : c+v ∈ ball c s := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    unfold v
    rw [dist_eq_norm] at hy
    rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,inv_mul_lt_iff₀ ht]
  have he := hw hz (interior_subset (hr hh)) (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel _ _)
  unfold v at he
  rw [smul_add,smul_inv_smul₀ ht.ne',← add_assoc,add_sub_cancel] at he
  exact he

theorem Host.space (h : Host n P) (hr : ball c s ⊆ interior (sectorSet P n u))
    (ht : 0 < t) (ht' : t < 1) (ha : 4*‖a‖ < t*s) :
    Space n a P (sectorSet P n u) (inset (sectorSet P n u) c t) := by
  have hw := h.sector_patch u
  have hh := sector_convex n u h.convex
  have hb (x) (hx : x ∈ inset (sectorSet P n u) c t) (y) (hy : dist y x ≤ 4*‖a‖) :=
    inset_room hh hr ht ht' hx (hy.trans_lt ha)
  exact ⟨hw.sub (inset_cut hw.cut _ ht') (fun x hx => hb x hx x (by
    rw [dist_self]; positivity)), h.sector_in _,fun _ _ _ hz _ hw => same_sector hz hw,hb⟩

theorem Host.enough (h : Host n P) (hn : 0 < n) (hu : Generic n u) (c : ℂ) (t : ℝ) :
    (1-t)^2 * area P ≤ 2*n*area (inset (sectorSet P n u) c t) := by
  rw [inset_size (h.sector_patch _).cut]
  linarith [mul_le_mul_of_nonneg_left (h.bound hn hu) (sq_nonneg (1-t))]

end Ngon.Six.Many
