import ViewMatrix
import Kernel

/-!
# Two families of views

D lists the placements x ↦ Aᵢ x + bᵢ, optionally followed by
the same linear reflection x ↦ c conj x. A view (s,z) first uses
the reflection if s is true, then turns by z.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Finset Kernel
open scoped ComplexConjugate Classical

variable {G I : Type*} [CommGroup G] {K : Subfield ℂ}

structure Plan (G I : Type*) where
  rev : I → Bool
  A : I → G
  b : I → ℂ

variable (R : Rot K G) (c : ℂ) (D : Plan G I)

def firstFlip (c : ℂ) (s : Bool) (b : ℂ) := if s then c * conj b else b
def see (y : Bool × G) (b : ℂ) := R.val y.2 * firstFlip c y.1 b

def nextView (s : Bool) (a : G) : Equiv.Perm (Bool × G) where
  toFun y :=
    if (y.1 ^^ s) then (true,y.2 * a⁻¹) else (false,y.2 * a)
  invFun y :=
    if y.1 then (!s,y.2 * a) else (s,y.2 * a⁻¹)
  left_inv := by
    rintro ⟨_|_,z⟩ <;> cases s <;> simp
  right_inv := by
    rintro ⟨_|_,z⟩ <;> cases s <;> simp

def moves : Moves (Bool × G) I where
  step i := nextView (D.rev i) (D.A i)
  shift i y := see R c y (firstFlip c (D.rev i) (D.b i))

def turnView (a : G) : Equiv.Perm (Bool × G) := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft a)

def flipView (a : G) : Equiv.Perm (Bool × G) where
  toFun y := (!y.1, a * y.2⁻¹)
  invFun y := (!y.1, a * y.2⁻¹)
  left_inv := by rintro ⟨_|_,z⟩ <;> simp [mul_left_comm a]
  right_inv := by rintro ⟨_|_,z⟩ <;> simp [mul_left_comm a]

theorem step_turn (a : G) (i : I) (y : Bool × G) :
    (moves R c D).step i (turnView a y) = turnView a ((moves R c D).step i y) := by
  obtain ⟨_|_,z⟩ := y <;> cases h : D.rev i <;>
    simp [moves, nextView, turnView, h, mul_assoc]

theorem step_flip (a : G) (i : I) (y : Bool × G) :
    (moves R c D).step i (flipView a y) = flipView a ((moves R c D).step i y) := by
  obtain ⟨_|_,z⟩ := y <;> cases h : D.rev i <;>
    simp [moves, nextView, flipView, h, mul_comm, mul_assoc]

theorem shift_turn (a : G) (i : I) (y : Bool × G) :
    (moves R c D).shift i (turnView a y) =
      AddMonoidHom.mulLeft (R.val a) ((moves R c D).shift i y) := by
  change R.val (a * y.2) * _ = R.val a * (R.val y.2 * _)
  rw [map_mul, mul_assoc]
  rfl

def reflMap : ℂ →+ ℂ :=
  (AddMonoidHom.mulLeft c).comp (starRingEnd ℂ).toAddMonoidHom

theorem shift_flip (hc : ‖c‖ = 1) (a : G) (i : I) (y : Bool × G) :
    (moves R c D).shift i (flipView a y) =
      ((AddMonoidHom.mulLeft (R.val a)).comp (reflMap c)) ((moves R c D).shift i y) := by
  change (moves R c D).shift i (flipView a y) = R.val a * (c * conj ((moves R c D).shift i y))
  have h : conj c = c⁻¹ := (Complex.inv_eq_conj hc).symm
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  change R.val (a * y.2⁻¹) * firstFlip c (!y.1) (firstFlip c (D.rev i) (D.b i)) =
    R.val a * (c * conj (R.val y.2 * firstFlip c y.1 (firstFlip c (D.rev i) (D.b i))))
  generalize firstFlip c (D.rev i) (D.b i) = w
  obtain ⟨_|_,z⟩ := y <;> simp [firstFlip, R.star, h] <;> field_simp

def target (s : Bool) (y : Bool × G) : Mass :=
  if y.2 = 1 then (if y.1 then (if s then 1 else 0) else 1) else 0

theorem target_bit (s : Bool) (y : Bool × G) :
    target s y = 0 ∨ target s y = 1 := by
  unfold target
  split_ifs <;> simp

variable [Fintype G]

theorem eval_target {L : Type*} [Ring L] (s : Bool) (f : Bool × G → L) :
    ∑ y, weight (target s y) • f y = (if s then f (true,1) else 0) + f (false,1) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;> simp [target, apply_ite weight, ite_smul]

theorem eval_mass (s : Bool) (f : Bool × G → Mass) :
    ∑ y, target s y * f y = (if s then f (true,1) else 0) + f (false,1) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;> simp [target, ite_mul]

theorem target_small (s : Bool) (k : ℕ) (hk : 3 ≤ k) : ¬ (k : ℤ) ∣ ∑ y : Bool × G, weight (target s y) := by
  have ht := eval_target (G := G) s (fun _ => (1 : ℤ))
  simp only [zsmul_eq_mul, Int.cast_id, mul_one] at ht
  rw [ht]
  intro hd
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd <;>
    have := Int.le_of_dvd (by decide) hd <;> omega

variable [Fintype I] {R c D} {r : ℂ} {B : Bool × G → Mass}

/-- A target seen once in the deck forces all components of a left
null vector to vanish. A twice-seen target forces opposite weights. -/
theorem signs {s : Bool} (he : Solves (moves R c D) r (target s) B)
    (hc : ‖c‖ = 1) (hr : minor r 0 ≠ 0) {u : Bool × G → Mass}
    (hu : Null (moves R c D) u) (a : G) :
    (if s then u (true,a) else 0) + u (false,a) = 0 ∧
    (if s then u (false,a) else 0) + u (true,a) = 0 := by
  have hi : Function.Injective (AddMonoidHom.mulLeft (R.val a)) := mul_right_injective₀ (R.ne a)
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  have hj : Function.Injective (reflMap c) :=
    (mul_right_injective₀ hn).comp (starRingEnd ℂ).injective
  have ha := hu.rotated he hr (target_bit s) (turnView a) _ hi
    (step_turn R c D a) (shift_turn R c D a)
  have hb := hu.rotated he hr (target_bit s) (flipView a)
    ((AddMonoidHom.mulLeft (R.val a)).comp (reflMap c)) (hi.comp hj)
    (step_flip R c D a) (shift_flip R c D hc a)
  rw [eval_mass s (fun y => u (turnView a y))] at ha
  rw [eval_mass s (fun y => u (flipView a y))] at hb
  exact ⟨by simpa [turnView] using ha, by simpa [flipView] using hb⟩

theorem paired {s : Bool} (he : Solves (moves R c D) r (target s) B)
    (hc : ‖c‖ = 1) (hr : minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0))
    (hk : 3 ≤ Fintype.card I) :
    s = true ∧ ∃ u : G → Mass, u ≠ 0 ∧
      Null (moves R c D) (fun y => if y.1 then -u y.2 else u y.2) := by
  obtain ⟨u, hn, hu⟩ := null_of_singular (singular he hr (target_small s _ hk))
  have hs := signs he hc hr.1 hu
  cases s
  · exfalso
    apply hn
    funext y
    obtain ⟨_|_,z⟩ := y
    · simpa using (hs z).1
    · simpa using (hs z).2
  · let v := fun z => u (false,z)
    have hv : (fun y : Bool × G => if y.1 then -v y.2 else v y.2) = u := by
      funext y
      obtain ⟨_|_,z⟩ := y
      · rfl
      · exact (eq_neg_of_add_eq_zero_left (hs z).1).symm
    refine ⟨rfl, v, fun hz => ?_, hv.symm ▸ hu⟩
    apply hn
    rw [← hv, hz]
    funext y
    simp

end Ngon.Six.Views
