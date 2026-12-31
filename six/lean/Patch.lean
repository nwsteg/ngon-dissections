import Routes
import OddFour.Rules

/-!
# Polygonal patches and integer combinations of triples

All identities in the patch calculus hold pointwise, even on shared
edges. A patch may be half-open. Its membership test is a finite
Boolean combination of real affine inequalities.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set
open OddFour (Rule Flat Form)
open scoped Classical ComplexConjugate

def Cut (U : Set ℂ) := Rule fun x => x ∈ U
def ink (U : Set ℂ) (x : ℂ) : ℤ := if x ∈ U then 1 else 0

inductive Step : (ℂ → ℤ) → Prop
  | zero : Step 0
  | cut {U : Set ℂ} (h : Cut U) : Step (ink U)
  | add {f g} (hf : Step f) (hg : Step g) : Step (f+g)
  | sub {f g} (hf : Step f) (hg : Step g) : Step (f-g)

variable {P U V : Set ℂ} {b u θ : ℝ} {x y : ℂ} {j : ℤ} {f g : ℂ → ℤ}

theorem Cut.inter (hu : Cut U) (hv : Cut V) : Cut (U ∩ V) := Rule.both hu hv

theorem Cut.diff (hu : Cut U) (hv : Cut V) : Cut (U \ V) := Rule.both hu (Rule.neg hv)

theorem Cut.pre {m : ℂ → ℂ} (hu : Cut U) (hm : Flat m) : Cut (m ⁻¹' U) := Rule.comp (p := fun x => x ∈ U) (u := m) hu hm

theorem Step.pre {m : ℂ → ℂ} (hf : Step f) (hm : Flat m) : Step (fun z => f (m z)) := by
  induction hf with
  | zero => exact .zero
  | cut h => exact .cut (h.pre hm)
  | add _ _ ih ig => exact .add ih ig
  | sub _ _ ih ig => exact .sub ih ig

@[simp] theorem ink_empty : ink ∅ = 0 := by ext; simp [ink]

theorem split_ink (U V : Set ℂ) : ink (U ∩ V) + ink (U \ V) = ink U := by
  funext x
  by_cases hv : x ∈ V <;> simp [ink,hv]

theorem ink_image {m r : ℂ → ℂ} (h₁ : Function.LeftInverse r m)
    (h₂ : Function.RightInverse r m) (U : Set ℂ) (x : ℂ) :
    ink (m '' U) x = ink U (r x) := by
  unfold ink
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [h₁ p]
  · exact fun h => ⟨_,h,h₂ _⟩

theorem split_image {m : ℂ → ℂ} (hm : Function.Injective m) (U V : Set ℂ) :
    ink (m '' (U ∩ V)) + ink (m '' (U \ V)) = ink (m '' U) := by
  rw [image_inter hm,image_sdiff hm,split_ink]

theorem move_inv (θ : ℝ) (j : ℤ) (x y : ℂ) :
    Function.RightInverse (move θ (-j) y x) (move θ j x y) := by
  intro t
  simpa using move_back θ (-j) y x t

theorem move_inj (θ : ℝ) (j : ℤ) (x y : ℂ) :
    Function.Injective (move θ j x y) :=
  Function.LeftInverse.injective (move_back θ j x y)

theorem move_flat (θ : ℝ) (j : ℤ) (x y : ℂ) : Flat (move θ j x y) :=
  (Flat.const _).add ((Flat.id.sub (.const _)).mul _)

theorem move_set (θ : ℝ) (j : ℤ) (x y : ℂ) (U : Set ℂ) :
    move θ (-j) y x '' (move θ j x y '' U) = U := by
  simp [Set.image_image,move_back]

theorem Cut.moved (hu : Cut U) (θ : ℝ) (j : ℤ) (x y : ℂ) :
    Cut (move θ j x y '' U) := by
  have h : move θ j x y '' U = (move θ (-j) y x) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      rwa [mem_preimage,move_back]
    · exact fun h => ⟨_,h,move_inv θ j x y _⟩
  rw [h]
  exact hu.pre (move_flat ..)

theorem arc_cont (a : ℂ) (θ : ℝ) : Continuous (arc a θ) := by
  unfold arc
  fun_prop

theorem arc_flat (a : ℂ) (θ : ℝ) : Flat (arc a θ) :=
  (Flat.const _).add ((Flat.id.sub (.const _)).mul _)

theorem arc_back (a : ℂ) (θ : ℝ) : Function.LeftInverse (arc a (-θ)) (arc a θ) := by
  intro x
  rw [← arc_add,neg_add_cancel,arc_zero]

theorem Cut.turned (hu : Cut U) (a : ℂ) (θ : ℝ) : Cut (arc a θ '' U) := by
  have h : arc a θ '' U = arc a (-θ) ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      rwa [mem_preimage,arc_back a θ p]
    · exact fun h => ⟨_,h,arc_cancel ..⟩
  rw [h]
  exact hu.pre (arc_flat ..)

def triple (u θ : ℝ) (U : Set ℂ) :=
  ink U + ink (arc (centre u) θ '' U) + ink (arc (centre u) (2*θ) '' U)

inductive Legal (P : Set ℂ) (b θ : ℝ) : (ℂ → ℤ) → Prop
  | zero : Legal P b θ 0
  | block {u : ℝ} {U : Set ℂ} (ha : axis b u) (hc : Cut U) (h₀ : U ⊆ P)
      (h₁ : arc (centre u) θ '' U ⊆ P) (h₂ : arc (centre u) (2*θ) '' U ⊆ P) :
      Legal P b θ (triple u θ U)
  | add {f g : ℂ → ℤ} (hf : Legal P b θ f) (hg : Legal P b θ g) : Legal P b θ (f+g)
  | sub {f g : ℂ → ℤ} (hf : Legal P b θ f) (hg : Legal P b θ g) : Legal P b θ (f-g)

theorem Legal.sum {ι : Type*} (s : Finset ι) {a : ι → ℂ → ℤ}
    (h : ∀ i ∈ s, Legal P b θ (a i)) : Legal P b θ (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Legal.three_steps (ha : axis b u) (hc : Cut U) (h₀ : U ⊆ P)
    (h₁ : arc (centre u) θ '' U ⊆ P) (h₂ : arc (centre u) (2*θ) '' U ⊆ P)
    (h₃ : arc (centre u) (3*θ) '' U ⊆ P) :
    Legal P b θ (ink U - ink (arc (centre u) (3*θ) '' U)) := by
  have he : arc (centre u) θ '' (arc (centre u) θ '' U) = arc (centre u) (2*θ) '' U := by
    simp only [image_image,← arc_add,two_mul]
  have he' : arc (centre u) (2*θ) '' (arc (centre u) θ '' U) =
      arc (centre u) (3*θ) '' U := by
    simp only [image_image,← arc_add,show 2*θ+θ = 3*θ by ring]
  have h := (Legal.block ha hc h₀ h₁ h₂).sub (Legal.block ha (hc.turned _ _) h₁
    (he.symm ▸ h₂) (he'.symm ▸ h₃))
  unfold triple at h
  rw [he,he'] at h
  convert h using 1
  abel

end Ngon.Six.Transport
