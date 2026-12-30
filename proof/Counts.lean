import RegularPolygon.Similarity
import RegularDissection.DividesFourSides
import RegularDissection.SidesDivideTwice

/-! Specializations of Qian Tang's regular polygon theorems.
    Run in the pinned dtq1997/polygon-dissection checkout. -/

namespace Ngon
open RegularPolygon OddFour

theorem multiples (n m : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) :
    CanDivide (polygon n) (m * n) := by
  have h : 1 * n ≤ m * n := Nat.mul_le_mul_right n hm
  exact RegularDissection.sides_divide_twice n _ hn (by omega) ⟨2 * m, by ring⟩

theorem six_per_side (n : ℕ) (hn : 3 ≤ n) :
    CanDivide (polygon n) (6 * n) :=
  multiples n 6 hn (by decide)

theorem ordered_pairs (n : ℕ) (hn : 3 ≤ n) :
    CanDivide (polygon n) (n * (n - 1)) := by
  rw [Nat.mul_comm]
  exact multiples n (n - 1) hn (by omega)

theorem heptagon : CanDivide (polygon 7) 42 :=
  six_per_side 7 (by decide)

theorem forty_two_of_dvd (n : ℕ) (hn : 3 ≤ n) (h : n ∣ 84) :
    CanDivide (polygon n) 42 :=
  RegularDissection.sides_divide_twice n _ hn (by decide) h

theorem forty_two_of_multiple (n : ℕ) (hn : 3 ≤ n) (h : 21 ∣ n) :
    CanDivide (polygon n) 42 := by
  obtain ⟨t, rfl⟩ := h
  exact RegularDissection.divides_four_sides _ _ hn (by decide) ⟨2 * t, by ring⟩

#print axioms multiples
#print axioms six_per_side
#print axioms ordered_pairs
#print axioms heptagon
#print axioms forty_two_of_dvd
#print axioms forty_two_of_multiple
end Ngon
