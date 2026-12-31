import BandRows
import SignCuts

/-!
# Simultaneous descent of two patches for arbitrary row length

Each endpoint produces r-1 new patches. Pair the two lists in order
and use the comparisons in the smaller layer. All sums use signed
integers, including at points on the cuts.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)


def Pair (N n r : ℕ) (b : ℝ) (k : ℕ) :=
  ∀ (m : Iso), Generated b (angle n) m → ∀ U, Cut U →
    U ⊆ layer N n b k → m '' U ⊆ layer N n b k →
    Built (shape N) b (angle n) r (ink U - ink (m '' U))

variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ} {m : Iso}
variable {f g : ℂ → ℤ}

theorem Pair.move (ih : Pair N n r b k) (hm : Generated b (angle n) m)
    {i j : Iso} (hi : Generated b (angle n) i) (hj : Generated b (angle n) j)
    (hc : Cut U) (hx : i '' U ⊆ layer N n b k) (hy : j '' (m '' U) ⊆ layer N n b k) :
    Built (shape N) b (angle n) r (ink (i '' U) - ink (j '' (m '' U))) := by
  let a := (i.symm.trans m).trans j
  have he : a '' (i '' U) = j '' (m '' U) := by
    simp only [a,image_image,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply]
  have hh := ih a ((hi.symm.trans hm).trans hj) _ (cut_image hc i) hx (by rwa [he])
  rwa [he] at hh

theorem split (P : Set ℂ) (b θ : ℝ) (r : ℕ) (m : Iso) :
    AdditiveTest (fun U => Built P b θ r (ink U - ink (m '' U))) := by
  intro V W h₁ h₂
  have hg := h₁.add h₂
  rwa [sub_add_sub_comm,split_ink,split_image m.injective] at hg

theorem split_many (P : Set ℂ) (b θ : ℝ) (r : ℕ) :
    AdditiveTest (fun U => Built P b θ r (r • ink U)) := by
  intro V W h₁ h₂
  have hg := h₁.add h₂
  rwa [← smul_add,split_ink] at hg

theorem Setup.pair (h : Setup N n r b) (k : ℕ) : Pair N n r b k := by
  induction k with
  | zero =>
    intro m hm U hc hx hy
    have hp {x : ℂ} (h : x ∈ layer N n b 0) : ‖x-O‖ ≤ 6/10 := by
      have he := h.2
      rw [Nat.cast_zero,zero_mul,add_zero] at he
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp he
    exact h.core hm hc (fun _ hu => hp (hx hu)) (fun _ hu => hp (hy hu))
  | succ k ih =>
    intro m hm U hc hx hy
    apply by_quadrant (split _ _ _ _ m) Flat.id hc
    intro V hv hv' x y hr hs hp
    apply by_quadrant (split _ _ _ _ m) (Views.iso_flat m) hv'
    intro W hw hw' t u ht hu hq
    have he := hw.trans hv
    obtain ⟨a,ha,hx',hg⟩ := h.row hr hs hw' (he.trans hx) (fun z hz => hp z (hw hz))
    obtain ⟨c,hc',hy',hf⟩ :=
      h.row ht hu (cut_image hw' m) ((image_mono he).trans hy)
        (by rintro _ ⟨z,hz,rfl⟩; exact hq z hz)
    have hh := Built.sum (Finset.range (r-1)) (a := fun j =>
        ink (a j '' W) - ink (c j '' (m '' W)))
      (fun j hj => ih.move hm (ha j) (hc' j) hw' (hx' j (Finset.mem_range.mp hj))
        (hy' j (Finset.mem_range.mp hj)))
    rw [Finset.sum_sub_distrib] at hh
    convert (hg.sub hf).sub hh using 1
    abel

theorem Setup.transport (h : Setup N n r b) (hm : Generated b (angle n) m)
    (hc : Cut U) (hx : U ⊆ shape N) (hy : m '' U ⊆ shape N) :
    Built (shape N) b (angle n) r (ink U - ink (m '' U)) := by
  obtain ⟨k,hk⟩ := h.full
  exact h.pair k m hm U hc (hx.trans hk) (hy.trans hk)

theorem Setup.copies (h : Setup N n r b) (hc : Cut U) (hx : U ⊆ shape N) :
    Built (shape N) b (angle n) r (r • ink U) := by
  obtain ⟨k,hk⟩ := h.full
  have hh : shape N ⊆ layer N n b (k+1) := by
    intro z hz
    refine ⟨hz,?_⟩
    rw [Nat.cast_succ]
    linarith [(hk hz).2,h.gain]
  apply by_quadrant (split_many _ _ _ _) Flat.id hc
  intro V hv hv' x y hr hs hp
  have hm := hv.trans hx
  obtain ⟨a,ha,hy,he⟩ := h.row hr hs hv' (hm.trans hh) hp
  have ht := Built.sum (Finset.range (r-1)) (a := fun j => ink V - ink (a j '' V))
    (fun j hj => h.transport (ha j) hv' hm ((hy j (Finset.mem_range.mp hj)).trans
      (layer_space ..)))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range] at ht
  have h₁ : r = (r-1)+1 := by have := h.count; omega
  convert he.add ht using 1
  rw [show r • ink V = (r-1) • ink V + ink V by
    rw [← succ_nsmul]; exact congrArg (· • ink V) h₁]
  abel

end Ngon.Six.Bands
