import Prototype
import Inradius

/-!
# Exact counts away from finitely many lines

A Boolean rule, or any integer linear combination of such rules, is
locally constant away from finitely many real affine lines. Equality on
a dense set therefore suffices there.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Filter Topology
open OddFour (Rule Flat Form)
open scoped Classical

abbrev Wall := {f : ℂ → ℝ // Form f ∧ ∃ x y, f x ≠ f y}

def Clear (s : Finset Wall) (z : ℂ) := ∀ l ∈ s, l.val z ≠ 0

def OffLines (p : ℂ → Prop) := ∃ s : Finset Wall, ∀ z, Clear s z → p z

theorem OffLines.and {p q : ℂ → Prop} (hp : OffLines p) (hq : OffLines q) :
    OffLines fun z => p z ∧ q z := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨s ∪ t,fun z hz => ⟨hs z (fun l h => hz l (Finset.mem_union_left _ h)),
    ht z (fun l h => hz l (Finset.mem_union_right _ h))⟩⟩

theorem OffLines.mono {p q : ℂ → Prop} (hp : OffLines p) (h : ∀ z, p z → q z) :
    OffLines q := by
  obtain ⟨s,hs⟩ := hp
  exact ⟨s,fun z hz => h z (hs z hz)⟩

def Stable {α : Sort*} (f : ℂ → α) :=
  OffLines fun z => ∀ᶠ w in 𝓝 z, f w = f z

theorem Stable.const {α : Sort*} (a : α) : Stable (fun _ => a) :=
  ⟨∅, fun _ _ => Eventually.of_forall fun _ => rfl⟩

theorem Stable.map {α β : Sort*} {f : ℂ → α} (hf : Stable f) (m : α → β) :
    Stable (fun z => m (f z)) :=
  OffLines.mono hf (fun _ h => h.mono (fun _ he => congrArg m he))

theorem Stable.pair {α β γ : Sort*} {f : ℂ → α} {g : ℂ → β}
    (hf : Stable f) (hg : Stable g) (m : α → β → γ) :
    Stable (fun z => m (f z) (g z)) := by
  apply (OffLines.and hf hg).mono
  rintro _ ⟨h,h'⟩
  filter_upwards [h,h'] with w hw hw'
  rw [hw,hw']

theorem stable_test {f : ℂ → ℝ} (hf : Form f) :
    Stable (fun z => 0 < f z) := by
  by_cases hn : ∃ x y, f x ≠ f y
  · let l : Wall := ⟨f,hf,hn⟩
    have hc : Continuous f := by
      obtain ⟨a,b,c,he⟩ := hf
      rw [funext he]
      fun_prop
    refine ⟨{l},fun z hz => ?_⟩
    have he : f z ≠ 0 := hz l (by simp)
    rcases he.lt_or_gt with h|h
    · have ht : ∀ᶠ w in 𝓝 z, f w < 0 := hc.continuousAt (Iio_mem_nhds h)
      exact ht.mono fun _ h' => propext (iff_of_false h'.not_gt h.not_gt)
    · have ht : ∀ᶠ w in 𝓝 z, 0 < f w := hc.continuousAt (Ioi_mem_nhds h)
      exact ht.mono fun _ h' => propext (iff_of_true h' h)
  push Not at hn
  exact ⟨∅,fun z _ => Eventually.of_forall fun w => by dsimp; rw [hn w z]⟩

theorem stable_rule {p : ℂ → Prop} (h : Rule p) : Stable p := by
  induction h with
  | lt hf => exact stable_test hf
  | neg _ ih => exact ih.map Not
  | both _ _ ih ig => exact ih.pair ig And

theorem Step.stable {f : ℂ → ℤ} (hf : Step f) : Stable f := by
  induction hf with
  | zero => exact Stable.const 0
  | cut hc => exact (stable_rule hc).map (fun p => if p then (1 : ℤ) else 0)
  | add _ _ ih ig => exact ih.pair ig (· + ·)
  | sub _ _ ih ig => exact ih.pair ig (· - ·)

theorem Step.three {f : ℂ → ℤ} (hf : Step f) (b θ : ℝ) :
    Step (Transport.three b θ f) :=
  (hf.add (hf.pre (arc_flat ..))).add (hf.pre (arc_flat ..))

theorem Step.six {f : ℂ → ℤ} (hf : Step f) (b θ : ℝ) : Step (Transport.six b θ f) :=
  (hf.three b θ).add ((hf.three b θ).pre Flat.star)

theorem off_lines_of_residual {f g : ℂ → ℤ} (hf : Step f) (hg : Step g)
    (h : ∀ᶠ z in residual ℂ, f z = g z) : OffLines (fun z => f z = g z) := by
  have hd : Dense {z | f z = g z} := dense_of_mem_residual h
  apply (OffLines.and hf.stable hg.stable).mono
  rintro z ⟨hp,hq⟩
  obtain ⟨w,hw,h₁,h₂⟩ := hd.inter_nhds_nonempty (t := {w | f w = f z ∧ g w = g z}) (hp.and hq)
  exact h₁.symm.trans (hw.trans h₂)

end Ngon.Six.Transport
