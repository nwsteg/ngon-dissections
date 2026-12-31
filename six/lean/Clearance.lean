import TurnSide
import Mathlib.Analysis.Convex.Topology

/-!
# Clearance in a convex region

The hypotheses used in the transport argument only involve two disks.
All estimates are in units of the outer radius.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Metric Complex

structure Region (P : Set ℂ) : Prop where
  closed : IsClosed P
  convex : Convex ℝ P
  small : ∀ {x}, ‖x‖ ≤ 898/1000 → x ∈ P
  large : ∀ {x}, x ∈ P → ‖x‖ ≤ 1

def Room (P : Set ℂ) (r : ℝ) (x : ℂ) := ∀ v : ℂ, ‖v‖ ≤ r → x + v ∈ P

variable {P : Set ℂ} {r s : ℝ} {x y : ℂ}

theorem Room.mono (hx : Room P r x) (hs : s ≤ r) : Room P s x :=
  fun v hv => hx v (hv.trans hs)

theorem Room.mem (hx : Room P r x) (hr : 0 ≤ r) : x ∈ P := by
  simpa using hx 0 (by simpa using hr)

theorem Room.nudge (hx : Room P r x) (hy : ‖y-x‖ + s ≤ r) : Room P s y := by
  intro v hv
  have := hx (y-x+v) ((norm_add_le _ _).trans (by linarith))
  rwa [show x + (y-x+v) = y+v by abel] at this

theorem Room.inside (hx : Room P r x) (hr : 0 < r) : x ∈ interior P := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  simpa using hx (y-x) hy.le

theorem Room.nearby (hx : Room P r x) (hy : ‖y-x‖ < r) : y ∈ interior P :=
  (hx.nudge (s := r - ‖y-x‖) (by linarith)).inside (by linarith)

theorem Room.mix (h : Region P) (hx : Room P r x) (hy : Room P r y)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Room P r ((1-u) • x + u • y) := by
  intro v hv
  have e := h.convex (hx v hv) (hy v hv) (sub_nonneg.mpr hu') hu (sub_add_cancel _ _)
  rw [smul_add, smul_add, show (1-u) • x + (1-u) • v + (u • y + u • v) =
    (1-u) • x + u • y + ((1-u) • v + u • v) by abel, Convex.combo_self (sub_add_cancel _ _) v] at e
  exact e

theorem Room.weighted (h : Region P) (hx : x ∈ P) (hy : Room P r y)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    Room P (u*r) ((1-u) • x + u • y) := by
  intro v hv
  have hn : ‖u⁻¹ • v‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu]
    exact hv
  have e := h.convex hx (hy _ hn) (sub_nonneg.mpr hu') hu.le (sub_add_cancel _ _)
  rw [smul_add, smul_inv_smul₀ hu.ne', ← add_assoc] at e
  exact e

theorem Region.inner (h : Region P) (hx : ‖x‖ < 893/1000) : Room P (5/1000) x :=
  fun v hv => h.small ((norm_add_le _ _).trans (by linarith))

theorem Region.compact (h : Region P) : IsCompact P := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset h.closed
  exact fun x hx => mem_closedBall.mpr (by simpa using h.large hx)

theorem Region.centre (h : Region P) {b u : ℝ} (hb : Allowed b) (hu : u = b ∨ u = -b) :
    Room P (12/1000) (centre u) :=
  fun _ hv => h.small ((norm_add_le _ _).trans (by linarith [centre_norm hb hu]))

end Ngon.Six.Transport
