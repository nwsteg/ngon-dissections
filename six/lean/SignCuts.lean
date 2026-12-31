import Generated
import QuadrantTurn

/-!
# Refinement along two affine tests

The lemma works at either end of an isometry. A test on an axis
is assigned to the nonpositive side, so there are no exceptional
points in the signed identities.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate
open RegThree
open OddFour (Form Flat Rule)

def AdditiveTest (Q : Set ℂ → Prop) := ∀ U V, Q (U ∩ V) → Q (U \ V) → Q U

variable {Q : Set ℂ → Prop} {U P : Set ℂ} {b θ : ℝ} {m : Iso}

theorem by_sign (h : AdditiveTest Q) {f : ℂ → ℝ} (hf : Form f) (hu : Cut U)
    (hw : ∀ V ⊆ U, Cut V → ∀ r, Sign r → (∀ z ∈ V, |f z| = r * f z) → Q V) : Q U := by
  let A := {z | 0 < f z}
  have ha : Cut A := Rule.lt hf
  apply h U A
  · refine hw _ inter_subset_left (hu.inter ha) 1 (Or.inl rfl) ?_
    intro z hz
    rw [one_mul,abs_of_pos (show 0 < f z from hz.2)]
  · refine hw _ sdiff_subset (hu.diff ha) (-1) (Or.inr rfl) ?_
    intro z hz
    rw [neg_one_mul,abs_of_nonpos (le_of_not_gt (show ¬0 < f z from hz.2))]

theorem by_quadrant (h : AdditiveTest Q) {f : ℂ → ℂ} (hf : Flat f) (hu : Cut U)
    (hw : ∀ V ⊆ U, Cut V → ∀ r s, Sign r → Sign s →
      (∀ z ∈ V, quadrant r s (f z)) → Q V) : Q U := by
  have hd := hf.sub (.const O)
  apply by_sign h hd.1 hu
  intro V hv hc r hr hx
  apply by_sign h hd.2 hc
  intro W hs hw' s hs' hy
  exact hw W (hs.trans hv) hw' r s hr hs' fun z hz => ⟨hx z (hs hz),hy z hz⟩

theorem split_pair (P : Set ℂ) (b θ : ℝ) (m : Iso) :
    AdditiveTest (fun U => Legal P b θ (ink U - ink (m '' U))) := by
  intro V W h₁ h₂
  have hg := h₁.add h₂
  rwa [sub_add_sub_comm,split_ink,split_image m.injective] at hg

theorem split_three (P : Set ℂ) (b θ : ℝ) :
    AdditiveTest (fun U => Legal P b θ (thrice (ink U))) := by
  intro V W h₁ h₂
  have hg := h₁.add h₂
  convert hg using 1
  rw [← split_ink V W]
  unfold thrice
  abel

end Ngon.Six.Transport.Tight
