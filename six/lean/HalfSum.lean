import Sector

/-!
# Adding the oriented sector and its mirror

We use the integer multiplicity of the dihedral fundamental domain
from RegularDissection, before any reduction modulo a prime.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Pentagon RegularDissection RegularDissection.Blocks Filter
open OddFour (body vertex polygon)
open scoped ComplexConjugate Classical

variable {n q : ℕ} {b : ℝ}

def half_sum (n : ℕ) := ∑ i : Fin n, ink (sector i).tri

theorem legal_half (hn : 7 ≤ n) (hb : Allowed b) (hq : Order q)
    (h : Small (angle q)) (hs : Supports n q) (ht : Shift b (angle q) (1/6)) :
    Legal (body n) b (angle q) (half_sum n) := by
  let : NeZero n := ⟨by omega⟩
  exact Legal.sum _ fun i _ => legal_sector hn hb hq h hs ht i

theorem residual_plane {p : Plane → Prop} (h : ∀ᶠ x in residual Plane, p x) :
    ∀ᶠ z in residual ℂ, p (complexToPlane z) := by
  obtain ⟨U,ho,hd,hU⟩ := eventually_residual.mp h
  exact eventually_residual.mpr ⟨complexToPlane ⁻¹' U,ho.preimage complexToPlane.continuous,
    hd.preimage complexToPlane.toHomeomorph.isOpenMap,fun _ hx => hU _ hx⟩

theorem wedge_count (hn : 3 ≤ n) :
    ∀ᶠ x in residual Plane, Wedge.orbit n (mark (Wedge.K n 1)) x = mark (polygon n) x := by
  have h := residual_move (Wedge.A n).toIsometryEquiv
    (p := fun x => dihedralSum n (mark (Fan.half n)) x = mark (Fan.frame n) x)
    (fundamental_count hn)
  filter_upwards [h] with x hx
  have he := Wedge.orbit_mark hn zero_lt_one x
  rw [inv_one,one_smul] at he
  rw [he]
  change dihedralSum n (mark (Fan.half n)) (Wedge.A n x) = mark (Fan.frame n) (Wedge.A n x)
    at hx
  rw [hx,mark_apply,mark_apply]
  exact if_congr (Wedge.A n).injective.mem_set_image rfl rfl

theorem avoid_outer (hn : 3 ≤ n) :
    ∀ᶠ x in residual Plane, ∀ i : Fin n, Wedge.radial n (spin i x) ≠ 1 := by
  let : NeZero n := ⟨by omega⟩
  have hv : Wedge.radial n 0 ≠ Wedge.radial n (vertex n 0) := by
    rw [(Wedge.vertex_zero hn).1]
    simp [Wedge.radial]
  exact eventually_all.mpr fun i =>
    residual_move (spin i).toIsometryEquiv ((Wedge.radial_affine n).avoid ⟨_,_,hv⟩ 1)

theorem half_value (z : ℂ)
    (h : ∀ i : Fin n, Wedge.radial n (spin i (complexToPlane z)) ≠ 1) :
    half_sum n z = ∑ i : Fin n, (mark (Wedge.K n 1) (spin i (complexToPlane z)) : ℤ) := by
  rw [half_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [ink,sector_iff,mark_apply,Wedge.mem,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    lt_iff_le_and_ne,h i,ne_eq,not_false_eq_true,and_true]

theorem mirror_sum (n : ℕ) [NeZero n] (x : Plane) :
    (∑ i : Fin n, (mark (Wedge.K n 1) (spin i (reflectIsometry x)) : ℤ)) =
      ∑ i : Fin n, (mark (Wedge.K n 1) (reflectLinear (spin i x)) : ℤ) := by
  simp only [show ∀ x, reflectLinear x = reflectIsometry x from fun _ => rfl,reflect_spin]
  exact (Equiv.sum_comp (Equiv.neg (Fin n))
    (fun i => (mark (Wedge.K n 1) (spin i (reflectIsometry x)) : ℤ))).symm

theorem half_cover (hn : 3 ≤ n) :
    ∀ᶠ z in residual ℂ, half_sum n z + half_sum n (conj z) = ink (body n) z := by
  let : NeZero n := ⟨by omega⟩
  have h := avoid_outer hn
  have hm := residual_move reflectIsometry h
  filter_upwards [residual_plane (wedge_count hn),residual_plane h,residual_plane hm]
    with z hz hx hy
  rw [OddFour.reflect_complex] at hy
  rw [half_value _ hx,half_value _ hy,← OddFour.reflect_complex,mirror_sum]
  have he := congrArg (Nat.cast : ℕ → ℤ) hz
  simp only [Wedge.orbit,Nat.cast_sum,Nat.cast_add,Finset.sum_add_distrib] at he
  rw [he,mark_apply,ink]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

end Ngon.Six.Transport
