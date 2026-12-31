import Obstruction
import Balance

/-! Independent replay of the necessary conditions for ordinary dissections. -/
open Ngon.Six
#check Views.lower_bound
#check Views.prime_period
#check Views.Balance.orientations
#print axioms Kernel.rank_bound
#print axioms Views.lower_bound
#print axioms Views.prime_period
#print axioms Views.heptagon
#print axioms Views.tetradecagon
#print axioms Views.six_seven
#print axioms Views.Balance.orientations_mod
#print axioms Views.Balance.orientations
#print axioms Views.Balance.orientations_even
#print axioms Views.Balance.dyadic_even
#print axioms Views.Balance.direct_dvd
#print axioms Views.Balance.even

example {P : Set RegThree.Plane} {f : Fin 6 → Views.Motion}
    (h : RegularDissection.Dissects (OddFour.polygon 7) P f) (hf : Views.Period f 49) :
    Views.Balance.Split f :=
  Views.Balance.orientations (p := 7) (e := 2) h (by decide) (by decide) (by decide) (by decide) hf

-- An even count can exceed the prime.
example {P : Set RegThree.Plane} {f : Fin 12 → Views.Motion}
    (h : RegularDissection.Dissects (OddFour.polygon 7) P f) (hf : Views.Period f 49) :
    Views.Balance.Split f :=
  Views.Balance.orientations_even (p := 7) (e := 2) h (by decide) (by decide)
    (by decide) (by decide) (by rw [Fintype.card_fin]; decide) hf

-- The dyadic obstruction has no upper bound on the piece count.
example {P : Set RegThree.Plane} {f : Fin 2027 → Views.Motion} {e : ℕ}
    (h : RegularDissection.Dissects (OddFour.polygon 8) P f) :
    ¬ Views.Period f (2^e) := by
  intro hf
  have he := Views.Balance.dyadic_even h (by decide) (by rw [Fintype.card_fin]; decide) hf
  rw [Fintype.card_fin,even_iff_two_dvd] at he
  exact (by decide : ¬2 ∣ 2027) he
