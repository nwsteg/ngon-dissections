import ProbeValues
import Normalize

/-!
# Integer combinations of closed polygonal regions

We allow overlap and negative signs, with no bound on the coefficients.
Each viewed prototype has finitely many endpoints in a given direction.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Set Complex
open Transport (ink ink_image)

inductive LinearRegions : (ℂ → ℤ) → Prop
  | zero : LinearRegions 0
  | region {U : Set ℂ} (h : Region U) : LinearRegions (ink U)
  | add {f g : ℂ → ℤ} (hf : LinearRegions f) (hg : LinearRegions g) : LinearRegions (f+g)
  | sub {f g : ℂ → ℤ} (hf : LinearRegions f) (hg : LinearRegions g) : LinearRegions (f-g)

variable {f : ℂ → ℤ} {d : ℂ} {n : ℕ}

theorem LinearRegions.view (hf : LinearRegions f) (g : Iso) :
    LinearRegions (fun z => f (g.symm z)) := by
  induction hf with
  | zero => exact .zero
  | @region U hu =>
    have he : ink (g '' U) = fun z => ink U (g.symm z) :=
      funext (ink_image g.symm_apply_apply g.apply_symm_apply U)
    rw [← he]
    exact .region (hu.image _)
  | add _ _ ih ig => exact .add ih ig
  | sub _ _ ih ig => exact .sub ih ig

theorem LinearRegions.shifted (hf : LinearRegions f) (hd : d ≠ 0) :
    ∃ u : Mass, ∀ s : ℂ, Edges (fun z => f (z-s)) d (X s * u) := by
  induction hf with
  | zero =>
    exact ⟨0,fun s => by rw [mul_zero]; exact .zero _⟩
  | @region U hu =>
    refine ⟨tips U d,fun s z => ?_⟩
    have he : ink (shift s U) = fun z => ink U (z-s) := by
      exact funext (ink_image (m := fun z => s+z) (r := fun z => z-s)
        (fun _ => add_sub_cancel_left ..) (fun _ => add_sub_cancel ..) U)
    have hs : Region (shift s U) := hu.image (IsometryEquiv.addLeft s)
    have hh := Endpoint.region hs z hd
    rwa [he,tip_shift,← hu.coeff hd,← shift_coeff] at hh
  | add _ _ ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    exact ⟨u+v, fun s => by rw [mul_add]; exact (hu s).add (hv s)⟩
  | sub _ _ ih ig =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := ig
    exact ⟨u-v, fun s => by rw [mul_sub]; exact (hu s).sub (hv s)⟩

theorem frame_region (hn : 0 < n) (ht : (interior (frame n 1)).Nonempty)
    (g : Iso) : Region (g '' frame n 1) := by
  have h : Cell (frame n 1) := ⟨⟨_,crown_finite hn,rfl⟩,ht⟩
  have hr : Region (frame n 1) := by
    exact ⟨{frame n 1},finite_singleton _,by simpa using h,by simp⟩
  exact hr.image g

theorem frame_edges (hn : 5 ≤ n) (ht : (interior (frame n 1)).Nonempty)
    (y : Circle) (j : ℕ) :
    Edges (ink (frame n y)) (rayDir n j) (row n (root n) 0 j y) := by
  intro z
  have hp : 0 < n := by omega
  have hb := frame_body hp ht y
  have hh : Region (frame n y) := by
    rw [← turn_frame]
    exact frame_region hp ht (rotation y).toIsometryEquiv
  have he := tip_frame (o := 0) hn (Circle.norm_coe y) hb j z
  rw [mul_zero,shift_zero] at he
  rw [← he]
  exact Endpoint.region hh _ (rayDir_ne hn j)

end Ngon.Six.Views
