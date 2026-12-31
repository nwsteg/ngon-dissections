import RootDeck
import Chords

/-!
# The number of matching views divides twice the period

The turning views of the target that agree with the polygon form a
subgroup of the deck. The reflected views contribute either a second
copy of that subgroup or none. No coprimality with the side count is
needed for this argument.
-/
noncomputable section
namespace Ngon.Six.Views.Balance
open RegThree Module Finset
open scoped Classical
variable {Y I G : Type*} [Fintype I] [CommGroup G]
variable {p n q e : ℕ} {K : Subfield ℂ} {R : Kernel.Rot K G} {c : ℂ} {D : Plan G I}

def matchGroup (q n : ℕ) : Subgroup (Spin q) where
  carrier := {z | spin q z ^ n = 1}
  mul_mem' := by
    intro x y hx hy
    change spin q x ^ n = 1 at hx
    change spin q y ^ n = 1 at hy
    change spin q (x*y) ^ n = 1
    rw [map_mul,mul_pow,hx,hy,one_mul]
  one_mem' := by change spin q 1 ^ n = 1; rw [map_one,one_pow]
  inv_mem' := by
    intro x hx
    change spin q x ^ n = 1 at hx
    change spin q x⁻¹ ^ n = 1
    have he : spin q x⁻¹ = (spin q x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,inv_mul_cancel,map_one]
    rw [he,inv_pow,hx,inv_one]

def targetHits (hq : 0 < q) (n : ℕ) (c : ℂ) (y : Bool × Spin q) :=
  hit n (facing (rotations hq) c y) 0

variable [Fintype (Spin q)]

theorem size (hq : 0 < q) (ha : aligned q n c) :
    ∑ y, weight (targetHits hq n c y) =
      if c^n = 1 then ((Nat.card (matchGroup q n) : ℤ) * 2) else Nat.card (matchGroup q n) := by
  have ht : (∑ z : Spin q, weight (hit n (spin q z) 0)) =
      (Nat.card (matchGroup q n) : ℤ) := by
    simp only [hit,apply_ite weight,weight_X,map_zero,sum_boole]
    have he : Nat.card (matchGroup q n) = (univ.filter fun z => spin q z ^ n = 1).card := by
      classical
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype (fun z : Spin q => spin q z ^ n = 1)
    rw [he]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change ∑ z : Spin q, weight (hit n (spin q z * c) 0) +
    ∑ z : Spin q, weight (hit n (spin q z) 0) = _
  rw [ht]
  rcases ha with ha|ha
  · rw [ite_eq_left ha,mul_two]
    have he : ∀ z : Spin q, hit n (spin q z * c) 0 = hit n (spin q z) 0 := by
      intro z
      rw [hit,hit,mul_pow,ha,mul_one]
    simpa only [he] using congrArg (· + (Nat.card (matchGroup q n) : ℤ)) ht
  have hn : c^n ≠ 1 := by simpa using ha 1
  rw [ite_eq_right hn]
  simp [hit,ha]

theorem indivisible (hq : 0 < q) (ha : aligned q n c)
    (hk : 3 ≤ Fintype.card I) (hc : (Fintype.card I).Coprime q) :
    ¬ (Fintype.card I : ℤ) ∣ ∑ y, weight (targetHits hq n c y) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hd : Nat.card (matchGroup q n) ∣ q := by
    have he := (matchGroup q n).card_subgroup_dvd_card
    rwa [show Nat.card (Spin q) = q from Complex.card_rootsOfUnity q] at he
  rw [size hq ha]
  intro h
  have hh : Fintype.card I ∣ Nat.card (matchGroup q n)*2 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    split at h
    · exact h
    exact dvd_mul_of_dvd_left h _
  have he := hc.dvd_of_dvd_mul_left (dvd_trans hh (Nat.mul_dvd_mul hd (dvd_refl 2)))
  have := Nat.le_of_dvd (by decide : 0 < 2) he
  omega

end Ngon.Six.Views.Balance
