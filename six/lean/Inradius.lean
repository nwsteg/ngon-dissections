import Inward
import RegularDissection.WedgeOrbit

/-!
# Two disks for a regular polygon

In the orientation of RegularDissection.Fan, use a rotation maximizing
the first coordinate. The two adjacent projections bound the second
coordinate. We use this argument also for points not yet known to
belong to the polygon.
-/
noncomputable section
namespace Ngon.Six.Transport
open Pentagon RegularDissection RegularDissection.Fan
open OddFour (alpha polygon body)
open Set

variable {n : ℕ}

theorem apothem (hn : 7 ≤ n) : (898 : ℝ)/1000 ≤ right n := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < alpha n := div_pos Real.pi_pos (by linarith)
  have hb : alpha n ≤ 45/100 := by
    rw [alpha, div_le_iff₀ (by linarith : 0 < (n : ℝ))]
    linarith [Real.pi_lt_d2]
  unfold right
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := alpha n)]

private theorem neighbour (hn : 3 ≤ n) (x : Plane)
    (h : ∀ i : Fin n, spin i x 0 ≤ x 0) :
    -(right n * x 1) ≤ height n * x 0 := by
  have h₁ := h ⟨1,by omega⟩
  have ha : 2 * Real.pi / n = 2 * alpha n := by unfold alpha; ring
  simp only [spin, linearRotate_apply_zero, Nat.cast_one, mul_one, ha,
    Real.cos_two_mul_eq_one_sub, Real.sin_two_mul] at h₁
  apply le_of_mul_le_mul_left _ (positive hn).2
  unfold right height
  linarith only [h₁]

private theorem extreme [NeZero n] (hn : 3 ≤ n) (x : Plane)
    (hx : ‖x‖ ≤ right n) (h : ∀ i : Fin n, spin i x 0 ≤ x 0) :
    x ∈ triangle n := by
  have h₃ : 3 ≤ n := by omega
  have hr (i : Fin n) : spin i (reflectIsometry x) 0 ≤ reflectIsometry x 0 := by
    rw [← reflectIsometry_apply_zero (spin _ _),reflect_spin,reflectIsometry_involutive,
      reflectIsometry_apply_zero]
    exact h _
  have hu := neighbour h₃ _ hr
  have hd : x 0 ≤ right n := calc
    _ ≤ ‖x 0‖ := le_abs_self _
    _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    _ ≤ _ := hx
  refine (mem_triangle h₃ x).mpr ⟨hd,?_,neighbour h₃ x h⟩
  simpa only [reflectIsometry_apply_one, reflectIsometry_apply_zero, mul_neg, neg_neg] using hu

theorem apothem_disk_of_three (hn : 3 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ right n) : z ∈ body n := by
  let : NeZero n := ⟨by omega⟩
  let x := linearRotate (-alpha n) (complexToPlane z)
  have hx : ‖x‖ ≤ right n := by simpa [x] using hz
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun i : Fin n => spin i x 0) Finset.univ_nonempty
  have he := extreme hn (spin i x) (by simpa using hx)
    (fun j => by rw [← spin_add]; exact hi _ (Finset.mem_univ _))
  have h := spin_frame (-i) (triangle_subset (by omega) he)
  rw [spin_neg_spin] at h
  exact (linearRotate (-alpha n)).injective.mem_set_image.mp h

theorem apothem_disk (hn : 7 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ right n) : z ∈ body n :=
  apothem_disk_of_three (by omega) hz

theorem disk_in_body (hn : 7 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 898/1000) : z ∈ body n :=
  apothem_disk hn (hz.trans (apothem hn))

theorem regular (hn : 7 ≤ n) : Region (body n) where
  closed := (OddFour.polygon_closed n).preimage complexToPlane.continuous
  convex := OddFour.body_convex n
  small := disk_in_body hn
  large := OddFour.body_size

end Ngon.Six.Transport
