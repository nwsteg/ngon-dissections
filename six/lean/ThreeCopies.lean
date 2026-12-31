import Transfer

/-!
# Tripling any patch

Move a near-boundary patch to where its first two turns fit, then
use the transport identities to remove the turns.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P U : Set ℂ} {b : ℝ} {q : ℕ}

theorem room_inside (H : Region P) (hb : Allowed b) (h : Small (angle q))
    {y : ℂ} (hy : Room P depth y) :
    y ∈ interior P ∧ arc (centre b) (angle q) y ∈ interior P ∧
      arc (centre b) (2*angle q) y ∈ interior P := by
  have hp : 0 < depth := depth_pos
  have he {t : ℝ} (ht : |t| ≤ 3*angle q) : arc (centre b) t y ∈ interior P :=
    hy.nearby ((short H hb h (.inl rfl) (hy.mem hp.le) ht).trans_lt
      (by linarith [h.gap,h.width]))
  exact ⟨hy.inside hp,he (abs_le.mpr (by constructor <;> linarith [h.pos])),
    he (abs_le.mpr (by constructor <;> linarith [h.pos]))⟩

theorem three_copies (H : Region P) (hb : Allowed b) (hq : Order q) (h : Small (angle q))
    (hc : Cut U) (hs : U ⊆ P) : Legal P b (angle q) (thrice (ink U)) := by
  refine compact_patches H.compact (Q := fun V => Legal P b (angle q) (thrice (ink V)))
    ?_ ?_ ?_ U hs hc
  · simp only [thrice,ink_empty,zero_add]
    exact .zero
  · intro V W h₁ h₂
    have he : thrice (ink V) = thrice (ink (V ∩ W)) + thrice (ink (V \ W)) := by
      nth_rw 1 [← split_ink V W]
      unfold thrice
      abel
    rw [he]
    exact h₁.add h₂
  intro x hx
  obtain ⟨y,j,p,hy⟩ := escape H hb h.pos h.short hx
  obtain ⟨V,hv,hx',hp⟩ := p.patches
  let m := move (angle q) j x y
  let W := interior P ∩ ((arc (centre b) (angle q) ⁻¹' interior P) ∩
    (arc (centre b) (2*angle q) ⁻¹' interior P))
  have ho : IsOpen W := isOpen_interior.inter
    ((isOpen_interior.preimage (arc_cont ..)).inter (isOpen_interior.preimage (arc_cont ..)))
  have hw : m x ∈ W := by
    rw [show m x = y from move_source ..]
    exact room_inside H hb h hy
  refine ⟨V ∩ (m ⁻¹' W),hv.inter (ho.preimage (move_cont ..)),⟨hx',hw⟩,?_⟩
  intro R hr hc' hs'
  have hm : m '' R ⊆ W := image_subset_iff.mpr fun _ hu => (hr hu).2
  have hm' : m '' R ⊆ P := fun _ hu => interior_subset (hm hu).1
  have ht := room_three H hb hq h (hc'.moved (angle q) j x y) hm'
    (image_subset_iff.mpr fun _ hu => interior_subset (s := P) (hm hu).2.1)
    (image_subset_iff.mpr fun _ hu => interior_subset (s := P) (hm hu).2.2)
  have hg := (hp R (fun _ hu => (hr hu).1) hc' hs' hm').thrice
  convert hg.add ht using 1
  unfold thrice
  abel

end Ngon.Six.Transport
