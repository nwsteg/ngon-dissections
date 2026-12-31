import Buckets

/-!
# Turns about an arbitrary centre and its mirror

The angular step is a full n-th of a circle. Their difference is
a translation. In the initial frame, each tick rotates that vector
back by one more step.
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

def wheel (n : ℕ) (a : ℂ) (k : ℕ) := revolve a (k * angle n)
def gap (n : ℕ) (a : ℂ) := (1-root n)*(conj a-a)

variable {n r : ℕ} {a : ℂ}

theorem wheel_at (n : ℕ) (a : ℂ) (k : ℕ) (x : ℂ) :
    wheel n a k x = a + root n ^ k * (x-a) := by
  change arc a (k * angle n) x = _
  rw [arc,Frequencies.wave_pow,Transport.root_circle]

theorem wheel_zero (n : ℕ) (a x : ℂ) : wheel n a 0 x = x := by
  simp [wheel_at]

theorem wheel_central (n k : ℕ) (x : ℂ) : wheel n 0 k x = root n ^ k*x := by
  simp [wheel_at]

theorem wheel_add (n : ℕ) (a : ℂ) (j k : ℕ) (x : ℂ) :
    wheel n a (j+k) x = wheel n a k (wheel n a j x) := by
  rw [wheel_at,wheel_at,wheel_at,pow_add]
  ring

theorem wheel_sector (a : ℂ) (i : Fin n) (j : Fin r) (x : ℂ) :
    wheel n a (sector i j).val x = wheel n a (i.val+j.val) x := by
  have he : n = orderOf (root n) := (primitive (Nat.zero_lt_of_lt i.isLt)).eq_orderOf
  have hp : root n ^ ((i.val+j.val)%n) = root n ^ (i.val+j.val) := by
    conv_lhs => arg 2; arg 2; rw [he]
    exact pow_mod_orderOf _ _
  rw [wheel_at,wheel_at]
  exact congrArg (fun t => a + t * (x-a)) hp

theorem wheel_move (hn : 0 < n) (a : ℂ) (i : ℕ) (x : ℂ) :
    dist (wheel n a i x) (wheel n 0 i x) ≤ 2*‖a‖ := by
  have hr := (primitive hn).norm'_eq_one hn.ne'
  rw [wheel_at,wheel_central,dist_eq_norm,mul_sub,← add_sub_assoc,
    add_sub_right_comm,add_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_pow,hr,one_pow,one_mul,two_mul]

theorem wheel_cancel (hn : 0 < n) (a : ℂ) (i : ℕ) (x : ℂ) :
    wheel n a i (conj (wheel n (conj a) i x)) = conj x := by
  have hu := (primitive hn).norm'_eq_one hn.ne'
  have hm : root n ^ i * conj (root n ^ i) = 1 := by
    rw [← inv_eq_conj (by rw [norm_pow,hu,one_pow])]
    exact mul_inv_cancel₀ (pow_ne_zero _ ((primitive hn).ne_zero hn.ne'))
  rw [wheel_at,wheel_at,map_add,map_mul,map_sub,starRingEnd_self_apply,add_sub_cancel_left,
    ← mul_assoc,hm,one_mul,add_sub_cancel]

theorem gap_nonzero (hn : 1 < n) (ha : conj a ≠ a) : gap n a ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr ((primitive (by omega : 0 < n)).ne_one hn).symm)
    (sub_ne_zero.mpr ha)

theorem mate (n : ℕ) (a x : ℂ) :
    wheel n (conj a) 1 x = wheel n a 1 x + gap n a := by
  rw [wheel_at,wheel_at,gap,pow_one]
  ring

theorem wheel_tick (hn : 0 < n) (a x : ℂ) (k : ℕ) :
    wheel n a (k+1) (x + tick (root n) (gap n a) k) = wheel n a (k+1) x + gap n a := by
  have hr := (primitive hn).ne_zero hn.ne'
  rw [wheel_at,wheel_at,add_sub_right_comm,mul_add,← add_assoc,tick,← mul_assoc,
    ← mul_pow,mul_inv_cancel₀ hr,one_pow,one_mul]

theorem wheel_travel (hn : 0 < n) (a x : ℂ) (i j : ℕ) :
    wheel n (conj a) j (wheel n a i x) =
      wheel n a (i+j) (x+travel (root n) (gap n a) i j) := by
  induction j with
  | zero => simp [wheel_zero,travel]
  | succ j ih =>
    have he : travel (root n) (gap n a) i (j+1) =
        travel (root n) (gap n a) i j + tick (root n) (gap n a) (i+j) :=
      Finset.sum_range_succ _ _
    rw [wheel_add n (conj a),ih,mate,← wheel_add,he,← add_assoc x,← Nat.add_assoc i j 1,wheel_tick hn]

end Ngon.Six.Many
