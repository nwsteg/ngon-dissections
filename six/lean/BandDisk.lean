import Generated
import InwardBlocks
import Blocks

/-!
# Whole-orbit comparisons in a disk

The inradius check works down to the regular pentagon. Our core routes
use turns of length three to describe a path. Those turns are realised
by signed differences of rows of length r.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)


structure Setup (N n r : ℕ) (b : ℝ) : Prop where
  count : 2 ≤ r
  short : 2*r < n
  size : n ≤ N
  divides : n ∣ N
  order : Order n
  unit : r.Coprime n
  small : tiny b
  narrow : 2*b ≤ slope n / 10

variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ} {m : Iso}
variable {f g : ℂ → ℤ}

theorem Setup.five (h : Setup N n r b) : 5 ≤ n := by
  have := h.count
  have := h.short
  omega

theorem angle_bound (hn : 5 ≤ n) : 0 < alpha n ∧ 4*alpha n < Real.pi := by
  have h : (4:ℝ) < n := by exact_mod_cast (show 4 < n by omega)
  have h' : (0:ℝ) < n := by linarith
  unfold alpha
  exact ⟨div_pos Real.pi_pos h', by
    rw [← mul_div_assoc,div_lt_iff₀ h']
    nlinarith [Real.pi_pos]⟩

theorem slope_positive (hn : 5 ≤ n) : 0 < slope n := by
  obtain ⟨h,h'⟩ := angle_bound hn
  exact Real.sin_pos_of_pos_of_lt_pi h (by linarith)

theorem Setup.turns (h : Setup N n r b) : Turns b (angle n) := by
  have hv := h.five
  have ho := h.order.unit
  have h₆ : n ≠ 6 := by
    intro he
    subst n
    revert ho
    decide
  by_cases h₇ : 7 ≤ n
  · exact Tight.turns h₇ h.small
  have h₅ : n = 5 := by omega
  refine ⟨h.small,?_⟩
  rw [h₅,E,circle,exp_ofReal_mul_I_im,angle]
  push_cast
  rw [show 3 * (2 * Real.pi / 5) = Real.pi / 5 + Real.pi by ring,Real.sin_add_pi]
  exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])).ne'

theorem disk (hn : 5 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 8/10) : z ∈ body n := by
  apply apothem_disk_of_three (by omega)
  have hh : (5:ℝ) ≤ n := by exact_mod_cast hn
  have he : alpha n ≤ Real.pi / 5 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh
  refine hz.trans (le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi
    (angle_bound hn).1.le (show Real.pi / 5 ≤ Real.pi by linarith [Real.pi_pos]) he))
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi / 5),Real.pi_lt_d2,Real.pi_pos]

theorem Setup.inside (h : Setup N n r b) (hu : axis b u) (hx : U ⊆ hub)
    (t : ℝ) : arc (centre u) t '' U ⊆ shape N := by
  rintro _ ⟨z,hz,rfl⟩
  apply disk (h.five.trans h.size)
  have hh : ‖z-O‖ ≤ 798/1000 := by
    simpa only [hub,mem_closedBall,dist_eq_norm] using hx hz
  have hc := centre_near h.small hu
  refine (norm_delta _ (centre u) _).trans ?_
  rw [arc,add_sub_cancel_left,norm_mul,circle_norm,one_mul]
  linarith [norm_delta z O (centre u),norm_sub_rev O (centre u)]

theorem Setup.core (h : Setup N n r b) (hm : Generated b (angle n) m)
    (hc : Cut U) (hx : ∀ x ∈ U, ‖x-O‖ ≤ 6/10) (hy : ∀ y ∈ m '' U, ‖y-O‖ ≤ 6/10) :
    Built (shape N) b (angle n) r (ink U - ink (m '' U)) :=
  hm.patch_in Built.zero Built.add Built.sub
    (fun hu hc hs => jump hu hc (h.inside hu hs) h.order.pos h.unit) h.turns hc hx hy

end Ngon.Six.Bands
