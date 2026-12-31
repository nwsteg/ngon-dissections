import PacketMap

/-!
# Least period of the 2r placements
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

open Views (Common)

def Least {ι : Type*} (g : ι → Iso) (q : ℕ) :=
  Common g q ∧ ∀ k, Common g k → q ∣ k

variable {n r : ℕ}

theorem step_vector (hn : 0 < n) (a : ℂ) (p : Index r) :
    (place n r a p 1 - place n r a p 0)^n = 1 := by
  obtain ⟨s,j⟩ := p
  have he : wheel n a j.val 1 - wheel n a j.val 0 = root n ^ j.val := by
    rw [wheel_at,wheel_at]
    ring
  have hh : (root n ^ j.val)^n = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,(primitive hn).pow_eq_one,one_pow]
  cases s
  · change (wheel n a j.val 1 - wheel n a j.val 0)^n = 1
    rw [he,hh]
  · change (conj (wheel n a j.val 1) - conj (wheel n a j.val 0))^n = 1
    rw [← map_sub,he,← map_pow,hh,map_one]

theorem period (hn : 0 < n) (hr : 2 ≤ r) (a : ℂ) : Least (place n r a) n := by
  constructor
  · intro i j t b h
    have he := step_vector hn a j
    rw [h,h,add_sub_add_left_eq_sub,← mul_sub,mul_pow,step_vector hn a,mul_one] at he
    exact he
  intro k h
  apply (primitive hn).dvd_of_pow_eq_one
  apply h (false,⟨0,by omega⟩) (false,⟨1,by omega⟩) (a-root n*a)
  intro z
  change wheel n a 1 z = _ + _ * wheel n a 0 z
  rw [wheel_zero,wheel_at,pow_one]
  ring

end Ngon.Six.Many
