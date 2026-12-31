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
#print axioms Views.Balance.orientations
#print axioms Views.Balance.even

example {P : Set RegThree.Plane} {f : Fin 6 → Views.Motion}
    (h : RegularDissection.Dissects (OddFour.polygon 7) P f) (hf : Views.Period f 49) :
    Views.Balance.Split f :=
  Views.Balance.orientations (p := 7) (e := 2) h (by decide) (by decide) (by decide) (by decide) hf
