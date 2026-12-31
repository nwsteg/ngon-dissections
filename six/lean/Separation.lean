import SevenFamily
import NegativeMass

/-!
# A strict separation for exactly the same six isometries

One period-seven family covers both polygons with integer weights, yet
the heptagon cannot be covered with even arbitrary nonnegative real
weights. All statements use the same pointwise confinement condition.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open RegThree Filter
open Transport.Tight (O place tiny tiny_sixth Data)
open Views (Slots SignedCount ExactPeriod)

variable {b : ℝ}

def RealCover (g : Slots → Iso) (f : ℂ → ℝ) :=
  (∀ x, f x ≠ 0 → ∀ i, g i x ∈ P) ∧
  (∀ᶠ x in residual ℂ, x ∈ P → ∑ i, f ((g i).symm x) = 1)

theorem must_subtract (hb : tiny b) {f : ℂ → ℝ}
    (h : RealCover (moves b) f) : ∃ x, f x < 0 := by
  by_contra! hp
  obtain ⟨hd,hi⟩ := bounds hb
  apply impossible hd hi (safe h.1) (fun _ => hp _) (fun _ => hp _)
  exact h.2.mono fun x hx hx' => (sum b f x).symm.trans (hx hx')

theorem signed_full {f : ℂ → ℤ} (h : SignedCount 7 (moves b) f) :
    Full (delta b) (front f) (back f) := by
  apply (Views.generic_of_lines h.cover).mono
  intro x hx hx'
  rw [← sum,hx]
  exact ite_eq_left hx'

theorem signed_negative (hb : tiny b) {f : ℂ → ℤ} (h : SignedCount 7 (moves b) f) :
    ∃ x, f x < 0 := by
  obtain ⟨hd,hi⟩ := bounds hb
  obtain ⟨x,_,he⟩ := witness hd hi (safe h.inside) (signed_full h)
  unfold front back at he
  by_contra! hp
  linarith [hp (turn (delta b) x + O),hp (conj (turn (delta b) x) + O)]

theorem separation :
    ∃ g : Slots → Iso, ExactPeriod g 7 ∧
      (∃ f, SignedCount 7 g f) ∧ (∃ r, SignedCount 14 g r) ∧
      (∀ f, SignedCount 7 g f → ∃ x, f x < 0) ∧
      (∀ f, RealCover g f → ∃ x, f x < 0) := by
  have ho : Transport.Order 7 := ⟨by decide,by decide⟩
  obtain ⟨b,hb,ht⟩ := tiny_sixth (by decide : 7 ≤ 7) ho
  have h₁ : Data 7 7 b := ⟨by decide,le_rfl,dvd_refl _,ho,hb⟩
  have h₂ : Data 14 7 b := ⟨by decide,by decide,by decide,ho,hb⟩
  exact ⟨moves b,Transport.Tight.exact b ho.pos,
    h₁.six (Transport.Supports.mult (dvd_refl _)) ht,
    h₂.six (Transport.Supports.double (by decide : Odd 7) (dvd_refl _)) ht,
    fun _ => signed_negative hb, fun _ => must_subtract hb⟩

end Ngon.Six.Seven
