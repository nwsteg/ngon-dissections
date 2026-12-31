import HalfSum
import Walls

/-!
# A signed six-copy theorem with confinement

This theorem allows negative integer weights. The count is one in the
polygon and zero outside, away from finitely many lines. Pointwise,
all six images of every nonzero point lie in the closed polygon.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Filter
open OddFour (body)
open scoped ComplexConjugate

def Confined (P : Set ℂ) (b θ : ℝ) (f : ℂ → ℤ) :=
  ∀ z, f z ≠ 0 →
    z ∈ P ∧ arc (centre b) θ z ∈ P ∧ arc (centre b) (2*θ) z ∈ P ∧
    conj z ∈ P ∧ conj (arc (centre b) θ z) ∈ P ∧ conj (arc (centre b) (2*θ) z) ∈ P

def SignedSix (n : ℕ) (b θ : ℝ) :=
  ∃ f : ℂ → ℤ, Step f ∧ Confined (body n) b θ f ∧
    OffLines (fun z => six b θ f z = ink (body n) z)

variable {n q : ℕ} {b : ℝ}

theorem signed_six (hn : 7 ≤ n) (hb : Allowed b) (hq : Order q)
    (h : Small (angle q)) (hs : Supports n q) (ht : Shift b (angle q) (1/6)) :
    SignedSix n b (angle q) := by
  have hn' : 3 ≤ n := by omega
  have hm : Symmetric (body n) := fun _ => OddFour.conj_mem_body
  obtain ⟨f,hf,hi,he⟩ := (legal_half hn hb hq h hs ht).prototype hm
  refine ⟨f,hf,?_,?_⟩
  · intro z hz
    obtain ⟨h₀,h₁,h₂⟩ := hi z hz
    exact ⟨h₀,h₁,h₂,(hm _).mpr h₀,(hm _).mpr h₁,(hm _).mpr h₂⟩
  · have hc : Cut (body n) := RegularDissection.polygon_rule hn'
    apply off_lines_of_residual (hf.six ..) (.cut hc)
    filter_upwards [half_cover hn'] with z h
    exact (he z).trans h

theorem signed_family (hn : 7 ≤ n) :
    ∃ b, Allowed b ∧ ∀ q : ℕ, Order q → Small (angle q) → Supports n q →
      SignedSix n b (angle q) := by
  obtain ⟨b,hb,ht⟩ := sixth hn
  exact ⟨b,hb,fun q hq h hs => signed_six hn hb hq h hs (ht q hq hs)⟩

theorem signed_pair (hn : 7 ≤ n) (ho : Odd n) :
    ∃ b, Allowed b ∧ ∀ q : ℕ, Order q → Small (angle q) → n ∣ q →
      SignedSix n b (angle q) ∧ SignedSix (2*n) b (angle q) := by
  obtain ⟨b,hb,ht⟩ := sixth hn
  refine ⟨b,hb,?_⟩
  intro q hq h hs
  have hr := Supports.mult hs
  exact ⟨signed_six hn hb hq h hr (ht q hq hr),signed_six (by omega) hb hq h
    (Supports.double ho hs) (ht q hq hr)⟩

end Ngon.Six.Transport
