import Approach

/-!
# A rotation orbit of length seven cannot be tiled by two families of triples

The result is pointwise, for arbitrary sets. Even an orbit through
a fixed point works because we count with multiplicity.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Filter
open Transport (Cut)
open Pentagon (complexToPlane)
open scoped Classical

open Transport (ink)
open Views (Slots)

def digit (k : Fin 3) : Fin 7 := ⟨k.val,by omega⟩

def centred (U : Set ℂ) (i : Slots) := tile (i.1,digit i.2) '' U

theorem wind_add (i j : Fin 7) (x : ℂ) :
    wind (i+j) x = wind i (wind j x) := by
  apply complexToPlane.injective
  rw [wind_plane,wind_plane,wind_plane,RegularDissection.spin_add]

theorem wind_reverse (i : Fin 7) (x : ℂ) :
    conj (wind i x) = wind (-i) (conj x) := by
  rw [← rewind]
  apply (wind i).injective
  rw [IsometryEquiv.apply_symm_apply,wind_at,wind_at,map_mul,← mul_assoc,
    ← inv_eq_conj (by rw [norm_pow,unit,one_pow]),
    mul_inv_cancel₀ (by intro he; have hh : ‖D^i.val‖ = 1 := by rw [norm_pow,unit,one_pow]
                        simp [he] at hh),one_mul]

theorem centred_sum (U : Set ℂ) (s : Bool) (k : Fin 3) (x : ℂ) :
    (∑ i, ink (centred U (s,k)) (wind i x)) =
    ∑ i, ink U (wind i (if s then conj x else x)) := by
  let e : Equiv.Perm (Fin 7) :=
    (if s then Equiv.neg _ else Equiv.refl _).trans (Equiv.addLeft (-(digit k)))
  have he (i : Fin 7) : (tile (s,digit k)).symm (wind i x) =
      wind (e i) (if s then conj x else x) := by
    rw [inv_tile]
    cases s
    · exact (wind_add _ _ _).symm
    · simp only [ite_true,wind_reverse]
      exact (wind_add _ _ _).symm
  have hi (i : Fin 7) :
      ink (centred U (s,k)) (wind i x) = ink U (wind (e i) (if s then conj x else x)) := by
    change ink (tile (s,digit k) '' U) _ = _
    rw [iso_image,← he]
    rfl
  simp only [hi]
  exact Equiv.sum_comp e (fun j => ink U (wind j (if s then conj x else x)))

theorem cannot_centre (U : Set ℂ) (x : ℂ) :
    ¬ ∀ j, (∑ i, ink (centred U i) (wind j x)) = 1 := by
  intro h
  have he := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun i _ => h i)
  rw [Finset.sum_comm,Fintype.sum_prod_type] at he
  simp only [centred_sum,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  omega

end Ngon.Six.Seven
