import Patch

/-!
# Uniform transport of small patches

Only internal positions must be strict. The endpoint conditions are
imposed on the patch itself, so this also treats boundary points.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P : Set ℂ} {b θ : ℝ} {x y z : ℂ} {j k : ℤ}

theorem image_join (θ : ℝ) (j k : ℤ) (x y z : ℂ) (U : Set ℂ) :
    move θ k y z '' (move θ j x y '' U) = move θ (j+k) x z '' U := by
  simp only [image_image,move_join]

/-- Any additive predicate admitting endpoint differences of three-step
paths can be transported along a road with strict internal vertices. -/
theorem Road.patches_in {Q : (ℂ → ℤ) → Prop} (hz : Q 0)
    (hadd : ∀ {f g}, Q f → Q g → Q (f+g))
    (hsub : ∀ {f g}, Q f → Q g → Q (f-g))
    (hstep : ∀ {u U}, axis b u → Cut U → U ⊆ P →
      arc (centre u) θ '' U ⊆ P → arc (centre u) (2*θ) '' U ⊆ P →
      arc (centre u) (3*θ) '' U ⊆ P → Q (ink U - ink (arc (centre u) (3*θ) '' U)))
    (p : Road b θ (interior P) x y j) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧
      ∀ U ⊆ V, Cut U → U ⊆ P → move θ j x y '' U ⊆ P →
        Q (ink U - ink (move θ j x y '' U)) := by
  induction p with
  | stay x =>
    refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
    intro U _ _ _ _
    rw [move_id,image_id,sub_self]
    exact hz
  | @block x u ha h₁ h₂ =>
    let a := centre u
    refine ⟨(arc a θ ⁻¹' interior P) ∩ (arc a (2*θ) ⁻¹' interior P),
      (isOpen_interior.preimage (arc_cont ..)).inter
        (isOpen_interior.preimage (arc_cont ..)), ⟨h₁,h₂⟩,?_⟩
    intro U hv hc h₀ h₃
    rw [move_block] at h₃ ⊢
    exact hstep ha hc h₀
      (image_subset_iff.mpr fun _ h => interior_subset (s := P) (hv h).1)
      (image_subset_iff.mpr fun _ h => interior_subset (s := P) (hv h).2) h₃
  | @reverse x y j p ih =>
    obtain ⟨V,hV,hx,h⟩ := ih
    let m := move θ (-j) y x
    refine ⟨m ⁻¹' V,hV.preimage (move_cont ..),by simpa [m] using hx,?_⟩
    intro U hv hc h₀ h₁
    have he : move θ j x y '' (m '' U) = U := by
      unfold m
      rw [image_join,neg_add_cancel,move_id,image_id]
    have hp := h (m '' U) (image_subset_iff.mpr hv) (hc.moved ..) h₁ (by rwa [he])
    rw [he] at hp
    simpa only [zero_sub,neg_sub] using (hsub hz hp)
  | @append x y z j k p q hy ih ig =>
    obtain ⟨V,hV,hx,h⟩ := ih
    obtain ⟨W,hW,hw,g⟩ := ig
    let m := move θ j x y
    refine ⟨V ∩ (m ⁻¹' (W ∩ interior P)),hV.inter ((hW.inter isOpen_interior).preimage
      (move_cont ..)), ⟨hx,by simpa [m] using (show y ∈ W ∩ interior P from ⟨hw,hy⟩)⟩,?_⟩
    intro U hv hc h₀ h₁
    have he : move θ k y z '' (m '' U) = move θ (j+k) x z '' U := image_join ..
    have hm : m '' U ⊆ P := image_subset_iff.mpr (fun _ hu => interior_subset (s := P) (hv hu).2.2)
    have hp := h U (fun _ hu => (hv hu).1) hc h₀ hm
    have hq := g (m '' U) (image_subset_iff.mpr fun _ hu => (hv hu).2.1)
      (hc.moved ..) hm (by rwa [he])
    rw [he] at hq
    have hh := hadd hp hq
    change Q ((ink U - ink (m '' U)) + (ink (m '' U) - _)) at hh
    rwa [sub_add_sub_cancel] at hh

theorem Road.patches (p : Road b θ (interior P) x y j) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧
      ∀ U ⊆ V, Cut U → U ⊆ P → move θ j x y '' U ⊆ P →
        Legal P b θ (ink U - ink (move θ j x y '' U)) :=
  p.patches_in Legal.zero Legal.add Legal.sub Legal.three_steps

end Ngon.Six.Transport
