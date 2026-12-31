import SevenRoots

/-!
# A family of placements with an exact angle of 2π/7

In coordinates centred on the heptagon the first turn has translation
part −d D⁴. The second is its inverse conjugated by reflection.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open RegThree

def turn (d : ℝ) : Iso :=
  (Views.revolve 0 (angle 7)).trans (IsometryEquiv.addRight (-(d:ℂ) * D^4))

def delta (b : ℝ) := 2 * Real.sin (alpha 7) * b

theorem turn_at (d : ℝ) (x : ℂ) : turn d x = D*x - d*D^4 := by
  change arc 0 (angle 7) x + -(d:ℂ) * D^4 = D*x - d*D^4
  rw [arc,D_eq,neg_mul,sub_zero,zero_add,sub_eq_add_neg]

theorem mate_at (d : ℝ) (x : ℂ) : turn (-d) x = D*x + d*D^4 := by
  rw [turn_at,ofReal_neg,neg_mul,sub_neg_eq_add]

theorem undo_at (d : ℝ) (x : ℂ) : D * ((turn d).symm x) = x + d*D^4 := by
  have he := (turn d).apply_symm_apply x
  rw [turn_at] at he
  exact sub_eq_iff_eq_add.mp he

theorem mate_undo_at (d : ℝ) (x : ℂ) : D * ((turn (-d)).symm x) = x - d*D^4 := by
  rw [undo_at,ofReal_neg,neg_mul,sub_eq_add_neg]

theorem turn_arc (b : ℝ) (x : ℂ) :
    arc (Transport.centre b) (angle 7) (x+Transport.Tight.O) =
      turn (delta b) x + Transport.Tight.O := by
  have hb := Transport.Tight.centre_eq b
  rw [sub_eq_iff_eq_add] at hb
  rw [turn_at,arc,hb,← D_eq]
  unfold delta
  linear_combination increment b

theorem turn_inverse (b : ℝ) (x : ℂ) :
    arc (Transport.centre b) (-angle 7) (x+Transport.Tight.O) =
      (turn (delta b)).symm x + Transport.Tight.O := by
  have ht := turn_arc b ((turn (delta b)).symm x)
  rw [IsometryEquiv.apply_symm_apply] at ht
  rw [← ht,Transport.arc_back]

theorem mirror_turn (d : ℝ) (x : ℂ) :
    conj (turn (-d) x) = (turn d).symm (conj x) := by
  apply (turn d).injective
  rw [IsometryEquiv.apply_symm_apply,turn_at,mate_at,map_add,map_mul,map_mul,map_pow,conj_ofReal]
  have hh : D * conj D = 1 := by rw [← inv_eq_conj unit,mul_inv_cancel₀ (by intro he; have hw := unit; simp [he] at hw)]
  have hc : D * conj D ^ 4 = D^4 := by
    calc
      _ = (D*conj D)^4 * D^4 := by
        rw [mul_pow,show D^4 * conj D^4 * D^4 = D * D^7 * conj D^4 by ring,power,mul_one]
      _ = D^4 := by rw [hh,one_pow,one_mul]
  rw [mul_add,← mul_assoc,hh,one_mul,mul_left_comm D (d:ℂ),hc,add_sub_cancel_right]

end Ngon.Six.Seven
