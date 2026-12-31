import RegThree.Endpoint

/-!
# Clear each chord separately

The directions of the standard minor at 0 are indexed by 1, 2 and 3.
For directions 1 and 2 use the minor at 1, with directions 3, 4, 5.
For direction 3 use the minor at 2, with directions 5, 6, 7. Every
index difference used lies strictly between 0 and n, even at n = 5.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree
open scoped ComplexConjugate

private theorem chord {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : b ≠ a) :
    axis (b-a) = -(a*b) := by
  have hna : a ≠ 0 := by intro e; simp [e] at ha
  have hnb : b ≠ 0 := by intro e; simp [e] at hb
  rw [axis, div_eq_iff (by exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr h)),
      map_sub, ← Complex.inv_eq_conj ha, ← Complex.inv_eq_conj hb]
  field_simp
  ring

private def Chord (r u : ℂ) :=
  u ≠ 0 ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ axis u = -(r^j)

variable {n : ℕ} {r : ℂ}

private theorem skew (hn : 5 ≤ n) (hr : IsPrimitiveRoot r n)
    {u v : ℂ} {i k : ℕ} (hnu : u ≠ 0) (hu : axis u = -(r^i))
    (hk : 2*k ≤ i+1 ∧ i ≤ 2*k) (hv : Chord r v) :
    Cancels (diff u) (diff (r^k * v)) := by
  obtain ⟨hnv,j,hj,hj',hv⟩ := hv
  have hrn := hr.ne_zero (by omega)
  have he : ‖r^k‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one (by omega), one_pow]
  apply cancels_skew hnu (mul_ne_zero (pow_ne_zero _ hrn) hnv)
  rw [axis_mul, axis_unit he, hv, mul_neg, hu, ← pow_mul, ← pow_add]
  intro h
  apply hr.pow_ne_one_of_pos_of_lt (l := k*2+j-i) (by omega) (by omega)
  apply mul_right_cancel₀ (pow_ne_zero i hrn)
  rw [← pow_add,Nat.sub_add_cancel (by omega),one_mul]
  exact neg_injective h

theorem clear_minor (hn : 5 ≤ n) (hr : IsPrimitiveRoot r n) :
    minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0) := by
  have he : ‖r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one (by omega)
  have he' : ‖r^2‖ = 1 := by rw [norm_pow, he, one_pow]
  have h1 := hr.ne_one (by omega)
  have h2 : r^2 ≠ r := by
    intro h
    have := hr.pow_inj (i := 2) (j := 1) (by omega) (by omega) (by simpa using h)
    omega
  have h3 := hr.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
  have c1 : Chord r (r - 1) :=
    ⟨sub_ne_zero.mpr h1,1,by decide,by decide,by simpa using chord (norm_one : ‖(1 : ℂ)‖ = 1) he h1⟩
  have c2 : Chord r (r^2 - r) :=
    ⟨sub_ne_zero.mpr h2,3,by decide,by decide,by rw [chord he he' h2, pow_succ' r 2]⟩
  have c3 : Chord r (r^2 - 1) :=
    ⟨sub_ne_zero.mpr h3,2,by decide,by decide,by simpa using chord (norm_one : ‖(1 : ℂ)‖ = 1) he' h3⟩
  have sep {u : ℂ} (hu : Chord r u) : Clears (minor r) (diff u) := by
    obtain ⟨hnu,i,hi,hi',hu⟩ := hu
    let k := (i+1)/2
    have hk : 2*k ≤ i+1 ∧ i ≤ 2*k := by unfold k; omega
    apply Cancels.clears (i := k)
    rw [minor_factor]
    exact (((cancels_unit _ (X_unit _)).mul (skew hn hr hnu hu hk c1)).mul
      (skew hn hr hnu hu hk c2)).mul (skew hn hr hnu hu hk c3)
  rw [minor_factor, pow_zero, one_mul, one_mul, one_mul]
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (X_unit _).ne_zero
    (diff_ne c1.1)) (diff_ne c2.1)) (diff_ne c3.1),
    (((clears_of_unit _ (X_unit _)).mul (sep c1)).mul (sep c2)).mul (sep c3)⟩

end Ngon.Six.Views
