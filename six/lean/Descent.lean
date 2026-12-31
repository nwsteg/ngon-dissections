import InwardBlocks
import SignCuts

/-!
# Signed descent on both endpoints at once

Subtract two legal triples, then subtract the differences for both
pairs of inward images. Each of the two recursive comparisons is
between patches in a strictly smaller layer.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate
open RegThree
open OddFour (Flat)

def Compare (N n : ℕ) (b : ℝ) (k : ℕ) :=
  ∀ (m : Iso), Generated b (angle n) m → ∀ U, Cut U →
    U ⊆ layer N n b k → m '' U ⊆ layer N n b k →
    Legal (shape N) b (angle n) (ink U - ink (m '' U))

variable {N n k : ℕ} {b : ℝ} {m g r : Iso} {U : Set ℂ}

theorem Compare.pair (ih : Compare N n b k) (hm : Generated b (angle n) m)
    (hg : Generated b (angle n) g) (hr : Generated b (angle n) r)
    (hc : Cut U) (hx : g '' U ⊆ layer N n b k) (hy : r '' (m '' U) ⊆ layer N n b k) :
    Legal (shape N) b (angle n) (ink (g '' U) - ink (r '' (m '' U))) := by
  let a := (g.symm.trans m).trans r
  have he : a '' (g '' U) = r '' (m '' U) := by
    simp only [a,image_image,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply]
  have hh := ih a ((hg.symm.trans hm).trans hr) _ (cut_image hc g) hx (by rwa [he])
  rwa [he] at hh

theorem Data.compare (h : Data N n b) (k : ℕ) : Compare N n b k := by
  induction k with
  | zero =>
    intro m hm U hc hx hy
    have hp {x : ℂ} (h : x ∈ layer N n b 0) : ‖x-O‖ ≤ 6/10 := by
      have he := h.2
      rw [Nat.cast_zero,zero_mul,add_zero] at he
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp he
    exact hm.patch (h.sides.trans h.size) (turns h.sides h.offset) hc
      (fun _ hu => hp (hx hu)) (fun _ hu => hp (hy hu))
  | succ k ih =>
    intro m hm U hc hx hy
    apply by_quadrant (split_pair _ _ _ m) Flat.id hc
    intro V hv hv' r s hr hs hp
    apply by_quadrant (split_pair _ _ _ m) (Views.iso_flat m) hv'
    intro W hw hw' t u ht hu hq
    have he := hw.trans hv
    obtain ⟨g₁,g₂,hg₁,hg₂,hx₁,hx₂,hg⟩ :=
      h.shrink hr hs hw' (he.trans hx) (fun z hz => hp z (hw hz))
    obtain ⟨f₁,f₂,hf₁,hf₂,hy₁,hy₂,hf⟩ :=
      h.shrink ht hu (cut_image hw' m) ((image_mono he).trans hy)
        (by rintro _ ⟨z,hz,rfl⟩; exact hq z hz)
    have h₁ := ih.pair hm hg₁ hf₁ hw' hx₁ hy₁
    have h₂ := ih.pair hm hg₂ hf₂ hw' hx₂ hy₂
    convert ((hg.sub hf).sub h₁).sub h₂ using 1
    abel

theorem Data.transport (h : Data N n b) (hm : Generated b (angle n) m) (hc : Cut U)
    (hx : U ⊆ shape N) (hy : m '' U ⊆ shape N) :
    Legal (shape N) b (angle n) (ink U - ink (m '' U)) := by
  obtain ⟨k,hk⟩ := h.full
  exact h.compare k m hm U hc (hx.trans hk) (hy.trans hk)

theorem Data.copies (h : Data N n b) (hc : Cut U) (hx : U ⊆ shape N) :
    Legal (shape N) b (angle n) (thrice (ink U)) := by
  obtain ⟨k,hk⟩ := h.full
  have hh : shape N ⊆ layer N n b (k+1) := by
    intro z hz
    refine ⟨hz,?_⟩
    rw [Nat.cast_succ]
    linarith [(hk hz).2,gain_pos h.sides h.offset]
  apply by_quadrant (split_three _ _ _) Flat.id hc
  intro V hv hv' r s hr hs hp
  have hm := hv.trans hx
  obtain ⟨g,f,hg,hf,hy,hz,he⟩ := h.shrink hr hs hv' (hm.trans hh) hp
  have h₁ := h.transport hg hv' hm (hy.trans (layer_space ..))
  have h₂ := h.transport hf hv' hm (hz.trans (layer_space ..))
  convert (he.add h₁).add h₂ using 1
  unfold thrice
  abel

end Ngon.Six.Transport.Tight
