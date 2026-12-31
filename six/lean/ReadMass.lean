import RegThree.Mass

/-!
# Testing integer point masses

The same operation is used with complex values to detect rank and
integer values to detect divisibility on a quotient of the plane.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree AddMonoidAlgebra Finset

variable {L : Type*} [Ring L]

def readAt (f : ℂ → L) : Mass →+ L :=
  liftNC (Int.castRingHom L).toAddMonoidHom (fun a => f a.toAdd)

@[simp]
theorem read_X (f : ℂ → L) (x : ℂ) : readAt f (X x) = f x := by
  simp [readAt, X]

theorem read_shift (f : ℂ → L) (x : ℂ) (u : Mass) :
    readAt f (X x * u) = readAt (fun t => f (t+x)) u := by
  induction u using AddMonoidAlgebra.induction_on with
  | of b =>
    change readAt f (X x * X b) = readAt (fun t => f (t + x)) (X b)
    rw [X_mul, read_X, read_X, add_comm]
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | smul n u hu =>
    rw [mul_smul_comm, map_zsmul, map_zsmul, hu]

theorem read_points (f : ℂ → L) (u : Mass) (s : Finset ℂ) (hs : u.coeff.support ⊆ s) :
    readAt f u = ∑ j : s, (u.coeff j : L) * f j := by
  change u.coeff.sum (fun x a => (a : L) * f x) = _
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)]
  exact sum_subtype s (fun _ => Iff.rfl) (fun x => (u.coeff x : L) * f x)

end Ngon.Six.Views
