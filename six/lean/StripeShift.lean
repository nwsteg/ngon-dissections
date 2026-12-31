import StripeCuts
import Advance

/-!
# The translations hidden in two rotations

Writing the three H positions as T positions requires two shifts.
A single affine coordinate sends those shifts to 1 and 2.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Transport (Cut)
open OddFour (Form Rule)
open scoped Classical

def shift (d : ℝ) (j : Fin 3) : ℂ :=
  if j = 0 then 0 else if j = 1 then 2*d*D^3 else 2*d*(D^3+D^2)

theorem two_turns (d : ℝ) (j : Fin 3) (x : ℂ) :
    advance (-d) j.val x = advance d j.val (x+shift d j) := by
  fin_cases j
  · simp [shift,advance_zero]
  · change turn (-d) x = turn d (x+2*d*D^3)
    rw [mate_at,turn_at]
    ring
  · change turn (-d) (turn (-d) x) = turn d (turn d (x+2*d*(D^3+D^2)))
    rw [mate_at,mate_at,turn_at,turn_at]
    ring

theorem double_turns (d : ℝ) (i : Fin 7) (j : Fin 3) (x : ℂ) :
    advance d i.val (advance (-d) j.val x) =
      advance d (roll (i.val+j.val)).val (x + shift d j) := by
  rw [cycle,Nat.add_comm,advance_add,two_turns]

theorem phase_add (d : ℝ) (x y : ℂ) : phase d (x+y) = phase d x + phase d y := by
  rw [phase,phase,phase,mul_add,add_re,add_div]

theorem phase_shift {d : ℝ} (hd : 0 < d) (j : Fin 3) :
    phase d (shift d j) = (j.val:ℝ) := by
  have hn : G ≠ 0 := by linarith [leftward]
  have he : (D * (2*d*D^3)).re = 2*d*G := by
    rw [show D * (2*d*D^3) = (↑(2*d:ℝ):ℂ)*D^4 by push_cast; ring,
      re_ofReal_mul,fourth]
  have hf : (D * (2*d*D^2)).re = 2*d*G := by
    rw [show D * (2*d*D^2) = (↑(2*d:ℝ):ℂ)*D^3 by push_cast; ring,
      re_ofReal_mul,G]
  fin_cases j
  · simp [shift,phase]
  · change phase d (2*d*D^3) = (↑(1:ℕ):ℝ)
    rw [phase,he,div_self (by positivity),Nat.cast_one]
  · change phase d (2*d*(D^3+D^2)) = (↑(2:ℕ):ℝ)
    rw [phase,mul_add,mul_add,add_re,he,hf,add_div,div_self (by positivity)]
    norm_num

theorem stripe_distinct {d : ℝ} (hd : 0 < d) {U : Set ℂ} {a j k : Fin 3} {x y : ℂ}
    (hx : x ∈ stripe d U a) (hy : y ∈ stripe d U a)
    (he : x + shift d j = y + shift d k) : j = k := by
  have hh := congrArg (fun z => ⌊phase d z⌋) he
  rw [phase_add,phase_add,phase_shift hd,phase_shift hd,
    Int.floor_add_natCast,Int.floor_add_natCast] at hh
  have hx' := hx.2
  have hy' := hy.2
  omega

end Ngon.Six.Seven
