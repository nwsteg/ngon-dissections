import WedgeRoom

/-!
# Repeated turns, with a bound on the displacement

The period is independent of the height. The error is measured from
the corresponding centred rotation.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal

def advance (d : ℝ) : ℕ → Iso
  | 0 => IsometryEquiv.refl ℂ
  | n+1 => (advance d n).trans (turn d)

theorem advance_zero (d : ℝ) (x : ℂ) : advance d 0 x = x := rfl

theorem advance_succ (d : ℝ) (n : ℕ) (x : ℂ) :
    advance d (n+1) x = turn d (advance d n x) := rfl

theorem advance_add (d : ℝ) (n m : ℕ) (x : ℂ) :
    advance d (n+m) x = advance d m (advance d n x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,advance_succ,ih,advance_succ]

theorem advance_formula (d : ℝ) (n : ℕ) (x : ℂ) :
    advance d n x = D^n*x + (1-D^n)*(-d*D^4/(1-D)) := by
  have hD : 1-D ≠ 0 := by
    intro he
    have hw := leftward
    rw [G,← sub_eq_zero.mp he] at hw
    norm_num at hw
  induction n with
  | zero => simp [advance_zero]
  | succ n ih =>
    rw [advance_succ,turn_at,ih,pow_succ]
    field_simp
    ring

def roll (n : ℕ) : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩

theorem mod_power (n : ℕ) : D^(roll n).val = D^n := by
  have he : 7 = orderOf D := (Transport.primitive (by decide : 0 < 7)).eq_orderOf
  change D ^ (n % 7) = _
  rw [he,pow_mod_orderOf]

theorem cycle (d : ℝ) (n : ℕ) (x : ℂ) :
    advance d (roll n).val x = advance d n x := by
  rw [advance_formula,advance_formula,mod_power]

theorem single_offset (d : ℝ) (x : ℂ) :
    dist (turn d x) (D*x) = |d| := by
  rw [turn_at,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow,
    unit,one_pow,mul_one,norm_real,Real.norm_eq_abs]

theorem advance_bound (d : ℝ) (n : ℕ) (x : ℂ) :
    dist (advance d n x) (D^n*x) ≤ n * |d| := by
  induction n with
  | zero => simp [advance_zero]
  | succ n ih =>
    rw [advance_succ,pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*_) |d|]
    refine (dist_triangle _ (D * advance d n x) _).trans ?_
    rw [single_offset]
    apply add_le_add_right
    rw [dist_eq_norm,← mul_sub,norm_mul,unit,one_mul,← dist_eq_norm]
    exact ih

theorem double_bound {d : ℝ} (hd : 0 < d) (i : Fin 7) (j : Fin 3) (x : ℂ) :
    dist (advance d i.val (advance (-d) j.val x)) (D^(roll (i.val+j.val)).val * x) ≤ 8*d := by
  rw [mod_power,pow_add,mul_assoc]
  refine (dist_triangle _ (advance d i.val (D^j.val*x)) _).trans ?_
  rw [IsometryEquiv.dist_eq]
  have hh := add_le_add (advance_bound (-d) j.val x) (advance_bound d i.val (D^j.val*x))
  rw [abs_neg,abs_of_pos hd,← add_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ hd.le)
  exact_mod_cast (show j.val + i.val ≤ 8 by omega)

end Ngon.Six.Seven
