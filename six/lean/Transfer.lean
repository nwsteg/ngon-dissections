import AlongRoad
import CoverPatches
import TurnOrder

/-!
# Transport in a convex region

Each permitted displacement is valid for the entire polygonal patch,
after finitely many cuts. The patch can reach the boundary.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P U : Set ℂ} {b θ : ℝ} {q : ℕ} {t : ℂ} {j : ℤ}

theorem transfer (H : Region P) (hb : Allowed b) (h : Small θ)
    (m : ℂ → ℂ) (hr : ∀ x, Related b θ x (m x) j)
    (hm : ∀ x, move θ j x (m x) = m)
    (hc : Cut U) (hs : U ⊆ P) (hd : m '' U ⊆ P) :
    Legal P b θ (ink U - ink (m '' U)) := by
  have hmi : Function.Injective m := hm 0 ▸ move_inj θ j 0 (m 0)
  have hmc : Continuous m := hm 0 ▸ move_cont θ j 0 (m 0)
  let F := P ∩ m ⁻¹' P
  have hf : IsCompact F := H.compact.inter_right (H.closed.preimage hmc)
  apply compact_patches hf (Q := fun V => Legal P b θ (ink V - ink (m '' V))) _ _ _
    U (subset_inter hs (image_subset_iff.mp hd)) hc
  · rw [image_empty,sub_self]
    exact .zero
  · intro V W h₁ h₂
    have hg := h₁.add h₂
    rwa [sub_add_sub_comm,split_ink,split_image hmi] at hg
  · rintro x ⟨hx,hx'⟩
    obtain ⟨V,hv,hv',hp⟩ := (all_paths H hb h hx hx' (hr x)).patches
    rw [hm] at hp
    exact ⟨V,hv,hv',fun W hw hc hs => hp W hw hc (fun _ hy => (hs hy).1)
      (image_subset_iff.mpr fun _ hy => (hs hy).2)⟩

theorem translate (H : Region P) (hb : Allowed b) (h : Small θ) (ht : Shift b θ t)
    (hc : Cut U) (hs : U ⊆ P) (hd : (fun x => x+t) '' U ⊆ P) :
    Legal P b θ (ink U - ink ((fun x => x+t) '' U)) := by
  refine transfer H hb h _ (j := 0) ?_ ?_ hc hs hd
  · intro x
    apply Related.of_shift
    rwa [add_sub_cancel_left]
  · intro x
    funext z
    simp only [move,zpow_zero,one_mul]
    abel

theorem turn (H : Region P) (hb : Allowed b) (hq : Order q) (h : Small (angle q))
    (hc : Cut U) (hs : U ⊆ P) (hd : arc (centre b) (angle q) '' U ⊆ P) :
    Legal P b (angle q) (ink U - ink (arc (centre b) (angle q) '' U)) := by
  obtain ⟨j,hj⟩ := hq.single b
  refine transfer H hb h _ (fun x => (hj x).1) ?_ hc hs hd
  intro x
  funext z
  rw [move,(hj x).2,arc,arc]
  ring

def thrice (f : ℂ → ℤ) := f+f+f

theorem Legal.thrice {f : ℂ → ℤ} (h : Legal P b θ f) :
    Legal P b θ (Transport.thrice f) :=
  (h.add h).add h

theorem room_three (H : Region P) (hb : Allowed b) (hq : Order q) (h : Small (angle q))
    (hc : Cut U) (hs : U ⊆ P) (h₁ : arc (centre b) (angle q) '' U ⊆ P)
    (h₂ : arc (centre b) (2*angle q) '' U ⊆ P) :
    Legal P b (angle q) (thrice (ink U)) := by
  have he : arc (centre b) (angle q) '' (arc (centre b) (angle q) '' U) =
      arc (centre b) (2*angle q) '' U := by simp only [image_image,← arc_add,two_mul]
  have p := turn H hb hq h hc hs h₁
  have r := turn H hb hq h (hc.turned _ _) h₁ (he.symm ▸ h₂)
  rw [he] at r
  have g := Legal.block (b := b) (.inl rfl) hc hs h₁ h₂
  convert ((g.add p).add p).add r using 1
  unfold thrice triple
  abel

end Ngon.Six.Transport
