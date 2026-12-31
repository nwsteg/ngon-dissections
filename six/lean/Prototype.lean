import Patch

/-!
# Turning the two families into a single signed prototype

Conjugation reverses the turns. Change the anchor of a reflected
triple from its first point to its last. The three points stay put
as an unordered family.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set
open OddFour (Flat)
open scoped ComplexConjugate

def Fits (P : Set ℂ) (b θ : ℝ) (f : ℂ → ℤ) :=
  ∀ z, f z ≠ 0 → z ∈ P ∧ arc (centre b) θ z ∈ P ∧ arc (centre b) (2*θ) z ∈ P

def Symmetric (P : Set ℂ) := ∀ z : ℂ, conj z ∈ P ↔ z ∈ P

def three (b θ : ℝ) (f : ℂ → ℤ) (z : ℂ) :=
  f z + f (arc (centre b) (-θ) z) + f (arc (centre b) (-(2*θ)) z)

def reflect_back (b θ : ℝ) (f : ℂ → ℤ) (z : ℂ) :=
  f (conj (arc (centre b) (2*θ) z))

def six (b θ : ℝ) (f : ℂ → ℤ) (z : ℂ) :=
  three b θ f z + three b θ f (conj z)

variable {P U : Set ℂ} {b θ : ℝ} {f g w : ℂ → ℤ}

theorem Fits.add (hf : Fits P b θ f) (hg : Fits P b θ g) : Fits P b θ (f+g) := by
  intro z h
  by_cases hz : f z = 0
  · apply hg z
    simpa [hz] using h
  exact hf z hz

theorem Fits.sub (hf : Fits P b θ f) (hg : Fits P b θ g) : Fits P b θ (f-g) := by
  intro z h
  by_cases hz : f z = 0
  · apply hg z
    simpa [hz] using h
  exact hf z hz

theorem Fits.cut (h₀ : U ⊆ P) (h₁ : arc (centre b) θ '' U ⊆ P)
    (h₂ : arc (centre b) (2*θ) '' U ⊆ P) : Fits P b θ (ink U) := by
  intro z h
  have hz : z ∈ U := by simpa [ink] using h
  exact ⟨h₀ hz,h₁ (mem_image_of_mem _ hz),h₂ (mem_image_of_mem _ hz)⟩

theorem arc_mirror (b θ : ℝ) (z : ℂ) :
    conj (arc (centre b) θ z) = arc (centre (-b)) (-θ) (conj z) := by
  have he : conj (centre b) = centre (-b) := by apply Complex.ext <;> simp [centre]
  rw [arc,arc,map_add,map_mul,map_sub,he,circle_neg]

theorem Fits.flip (hp : Symmetric P) (hf : Fits P (-b) θ f) :
    Fits P b θ (reflect_back b θ f) := by
  intro z h
  obtain ⟨h₂,h₁,h₀⟩ := hf _ h
  have ha : arc (centre (-b)) θ (conj (arc (centre b) (2*θ) z)) =
      conj (arc (centre b) θ z) := by
    rw [arc_mirror,arc_mirror,← arc_add,show θ + -(2*θ) = -θ by ring]
  have hc : arc (centre (-b)) (2*θ) (conj (arc (centre b) (2*θ) z)) = conj z := by
    rw [arc_mirror,arc_cancel]
  rw [ha] at h₁
  rw [hc] at h₀
  exact ⟨(hp _).mp h₀,(hp _).mp h₁,(hp _).mp h₂⟩

theorem triple_value (U : Set ℂ) (b θ : ℝ) (z : ℂ) :
    triple b θ U z = three b θ (ink U) z := by
  have h (t : ℝ) := ink_image (arc_back (centre b) t)
    (show Function.RightInverse (arc (centre b) (-t)) (arc (centre b) t)
      from fun z => arc_cancel ..) U z
  simp only [triple,three,Pi.add_apply,h]

theorem three_flip (b θ : ℝ) (f : ℂ → ℤ) (z : ℂ) :
    three b θ (reflect_back b θ f) z = three (-b) θ f (conj z) := by
  simp only [three,reflect_back,add_neg_cancel,arc_zero,← arc_add,show 2*θ + -θ = θ by ring,arc_mirror]
  abel

theorem six_add (b θ : ℝ) (f g : ℂ → ℤ) (z : ℂ) :
    six b θ (f+g) z = six b θ f z + six b θ g z := by
  simp only [six,three,Pi.add_apply]
  abel

theorem six_sub (b θ : ℝ) (f g : ℂ → ℤ) (z : ℂ) :
    six b θ (f-g) z = six b θ f z - six b θ g z := by
  simp only [six,three,Pi.sub_apply]
  abel

theorem Legal.prototype (hp : Symmetric P) (hw : Legal P b θ w) :
    ∃ f : ℂ → ℤ, Step f ∧ Fits P b θ f ∧ ∀ z, six b θ f z = w z + w (conj z) := by
  induction hw with
  | zero => exact ⟨0,.zero,by simp [Fits],by simp [six,three]⟩
  | @block u U ha hc h₀ h₁ h₂ =>
    have hs := Fits.cut h₀ h₁ h₂
    rcases ha with rfl|rfl
    · exact ⟨ink U,.cut hc,hs,fun z => by rw [six,triple_value,triple_value]⟩
    refine ⟨reflect_back b θ (ink U),(Step.cut hc).pre
      (Flat.star.comp (arc_flat _ _)),hs.flip hp,?_⟩
    intro z
    rw [six,three_flip,three_flip,starRingEnd_self_apply,triple_value,triple_value,add_comm]
  | add _ _ ih ig =>
    obtain ⟨f,hf,hf',p⟩ := ih
    obtain ⟨g,hg,hg',q⟩ := ig
    refine ⟨_,hf.add hg,hf'.add hg',fun z => ?_⟩
    rw [six_add,p,q,Pi.add_apply,Pi.add_apply]
    abel
  | sub _ _ ih ig =>
    obtain ⟨f,hf,hf',p⟩ := ih
    obtain ⟨g,hg,hg',q⟩ := ig
    refine ⟨_,hf.sub hg,hf'.sub hg',fun z => ?_⟩
    rw [six_sub,p,q,Pi.sub_apply,Pi.sub_apply]
    abel

end Ngon.Six.Transport
