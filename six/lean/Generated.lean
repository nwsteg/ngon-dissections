import MiddlePaths

/-!
# Isometries available for signed patch comparisons

A generated motion specifies the rotation part as well as its action
on one point. The middle disk admits any such comparison.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate
open RegThree

def Generated (b θ : ℝ) (m : Iso) :=
  ∃ j, (∀ x, Related b θ x (m x) j) ∧ ∀ x, move θ j x (m x) = m

variable {b θ u : ℝ} {g m : Iso} {U V : Set ℂ} {n N : ℕ} {t : ℂ}

theorem cut_image (h : Cut U) (m : Iso) : Cut (m '' U) := by
  rw [show m '' U = m.symm ⁻¹' U from m.toEquiv.image_eq_preimage_symm U]
  exact h.pre (Views.iso_flat _)

theorem Generated.symm (h : Generated b θ g) : Generated b θ g.symm := by
  obtain ⟨j,hr,hm⟩ := h
  refine ⟨-j,fun x => ?_,fun x => ?_⟩
  · simpa only [IsometryEquiv.apply_symm_apply] using (hr (g.symm x)).back
  · funext z
    have he := hm (g.symm x)
    rw [IsometryEquiv.apply_symm_apply] at he
    apply g.injective
    rw [IsometryEquiv.apply_symm_apply, ← he, move_inv θ j (g.symm x) x z]

theorem Generated.trans (h : Generated b θ g) (h' : Generated b θ m) :
    Generated b θ (g.trans m) := by
  obtain ⟨j,hr,hm⟩ := h
  obtain ⟨k,hr',hm'⟩ := h'
  refine ⟨j+k,fun x => (hr x).seq (hr' _),?_⟩
  intro x
  funext z
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,← move_join θ j k x (g x),hm,hm']

theorem generated_shift (h : Shift b θ t) : Generated b θ (IsometryEquiv.addRight t) := by
  refine ⟨0,fun x => Related.of_shift ?_,fun x => ?_⟩
  · rwa [IsometryEquiv.addRight_apply,add_sub_cancel_left]
  · funext z
    simp only [IsometryEquiv.addRight_apply,move,zpow_zero,one_mul]
    abel

theorem generated_turn (ho : Order n) (hu : axis b u) :
    Generated b (angle n) (Views.revolve (centre u) (angle n)) := by
  obtain ⟨j,hj⟩ := ho.single b
  refine ⟨j,fun x => ?_,fun x => ?_⟩
  · change Shift b (angle n) (arc (centre u) (angle n) x - around b (angle n) j x)
    rcases hu with rfl|rfl
    · exact (hj x).1
    · have hh := (Shift.diff b ho (primitive ho.pos).pow_eq_one).neg
      rw [root_circle] at hh
      convert hh using 1
      rw [around,(hj x).2,arc]
      ring
  · funext z
    change move (angle n) j x (arc _ _ x) z = arc _ _ z
    rw [move,(hj x).2,arc,arc]
    ring

theorem Generated.patch_in {Q : (ℂ → ℤ) → Prop} (hz : Q 0)
    (hadd : ∀ {f g}, Q f → Q g → Q (f+g))
    (hsub : ∀ {f g}, Q f → Q g → Q (f-g))
    (hstep : ∀ {u U}, axis b u → Cut U → U ⊆ hub →
      Q (ink U - ink (arc (centre u) (3*θ) '' U)))
    (h : Turns b θ) (hg : Generated b θ g)
    (hc : Cut U) (hx : ∀ x ∈ U, ‖x-O‖ ≤ 6/10) (hy : ∀ y ∈ g '' U, ‖y-O‖ ≤ 6/10) :
    Q (ink U - ink (g '' U)) := by
  obtain ⟨j,hr,hm⟩ := hg
  let B := closedBall O (6/10)
  let F := B ∩ g ⁻¹' B
  have hf : IsCompact F := (isCompact_closedBall ..).inter_right
    (isClosed_closedBall.preimage g.continuous)
  have hu : U ⊆ F := by
    intro x h
    exact ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx x h),
      mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy (g x) ⟨_,h,rfl⟩)⟩
  have normB {x : ℂ} (h : x ∈ B) : ‖x-O‖ ≤ 6/10 := by
    rwa [← dist_eq_norm,← mem_closedBall]
  have hb : B ⊆ hub := by
    intro x hx
    rw [hub,mem_closedBall,dist_eq_norm]
    linarith [normB hx]
  apply compact_patches hf (Q := fun V => Q (ink V - ink (g '' V))) _ _ _ U hu hc
  · rw [image_empty,sub_self]; exact hz
  · intro V W h₁ h₂
    have hg := hadd h₁ h₂
    rwa [sub_add_sub_comm,split_ink,split_image g.injective] at hg
  · rintro x ⟨hx,hx'⟩
    obtain ⟨V,hv,hv',hp⟩ := (core_paths h (normB hx) (normB hx') (hr x)).patches_in
      hz hadd hsub (fun ha hc hs _ _ _ => hstep ha hc hs)
    rw [hm] at hp
    exact ⟨V,hv,hv',fun W hw hc hs => hp W hw hc (fun _ hy => hb (hs hy).1)
      (image_subset_iff.mpr fun _ hy => hb (hs hy).2)⟩

theorem Generated.patch (hn : 7 ≤ N) (h : Turns b θ) (hg : Generated b θ g)
    (hc : Cut U) (hx : ∀ x ∈ U, ‖x-O‖ ≤ 6/10) (hy : ∀ y ∈ g '' U, ‖y-O‖ ≤ 6/10) :
    Legal (shape N) b θ (ink U - ink (g '' U)) := by
  apply hg.patch_in Legal.zero Legal.add Legal.sub _ h hc hx hy
  intro u W ha hw hs
  have hr (z : ℂ) (hz : z ∈ W) : ‖z - O‖ ≤ 798/1000 := by
    simpa only [hub,mem_closedBall,dist_eq_norm] using hs hz
  have hi (t : ℝ) : arc (centre u) t '' W ⊆ shape N := by
    rintro _ ⟨z,hz,rfl⟩
    apply interior_subset
    apply middle hn
    have hh := centre_near h.small (.inl rfl)
    rw [norm_sub_rev] at hh
    linarith [norm_delta (arc (centre u) t z) (centre b) O, arc_bound h.small ha z t,
      norm_delta z O (centre b),norm_sub_rev (centre b) O,hr z hz]
  exact Legal.three_steps ha hw (fun z hz => interior_subset (middle hn (by linarith [hr z hz])))
    (hi _) (hi _) (hi _)

end Ngon.Six.Transport.Tight
