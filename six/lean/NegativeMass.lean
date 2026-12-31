import CountChain

/-!
# Negative mass is compulsory on an open set

The generic count suffices. There is no regularity assumption on the
two weight functions and they need not agree under any symmetry.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open Filter

variable {K : Type*} {d : ℝ}

def Full [Add K] [One K] (d : ℝ) (f g : ℂ → K) :=
  ∀ᶠ p in residual ℂ, p ∈ P → total d f g p = 1

theorem correction [CommRing K] {f g : ℂ → K} (hd : 0 < d) (hs : Safe d f g)
    (hc : Full d f g) :
    ∀ᶠ x in residual ℂ, Band d x → f (turn d x) + g (turn d x) = -1 := by
  let h := (turn d).trans (turn (-d))
  unfold Full at hc
  filter_upwards [hc,Views.generic_transform (turn d) hc,Views.generic_transform h hc]
    with x hx hy hz
  intro hb
  obtain ⟨h₁,h₂,h₃,_⟩ := hb.inside hd (y := turn d x) (z := h x) rfl rfl
  have he := hb.identity hd hs (y := turn d x) (z := h x) rfl rfl
  rw [hx h₁,hy h₂,hz h₃] at he
  exact (eq_neg_iff_add_eq_zero.mpr (by linear_combination -he))

theorem witness [CommRing K] {f g : ℂ → K} (hd : 0 < d) (hi : d ≤ 10/11)
    (hs : Safe d f g) (hc : Full d f g) :
    ∃ x, Band d x ∧ f (turn d x) + g (turn d x) = -1 := by
  have hw := correction hd hs hc
  have hh := dense_of_mem_residual hw
  obtain ⟨x,hx⟩ := Band.some hd hi
  obtain ⟨z,hz,hz'⟩ := hh.inter_nhds_nonempty ((Band.open d).mem_nhds hx)
  exact ⟨z,hz',hz hz'⟩

theorem impossible {f g : ℂ → ℝ} (hd : 0 < d) (hi : d ≤ 10/11)
    (hs : Safe d f g) (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) : ¬ Full d f g := by
  intro hc
  obtain ⟨x,_,he⟩ := witness hd hi hs hc
  linarith [hf (turn d x), hg (turn d x)]

end Ngon.Six.Seven
