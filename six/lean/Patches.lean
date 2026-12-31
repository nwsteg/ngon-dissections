import Ordinary

/-!
# Counting the convex pieces

The complexity measure is a cover by at most M closed convex patches.
They may touch or overlap. The constructed patches come from convex
polygonal slices.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Filter
open Transport (Cut)
open Pentagon (complexToPlane)
open scoped Classical

def Patches (M : ℕ) (U : Set ℂ) :=
  ∃ (m : ℕ) (V : Fin m → Set ℂ), m ≤ M ∧
    (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧ U = ⋃ i, V i

variable {U : Set ℂ} {M N : ℕ} {b t r : ℝ} {c : ℂ}

theorem Patches.mono (h : Patches M U) (hm : M ≤ N) : Patches N U := by
  obtain ⟨m,V,he,hv,hh⟩ := h
  exact ⟨m,V,he.trans hm,hv,hh⟩

theorem patches_of {ι : Type*} [Fintype ι] {V : ι → Set ℂ} (hm : Fintype.card ι ≤ M)
    (hv : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) : Patches M (⋃ i, V i) := by
  let e := Fintype.equivFin ι
  refine ⟨_,fun j => V (e.symm j),hm,fun j => hv _,?_⟩
  ext x
  rw [mem_iUnion,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,by rwa [e.symm_apply_apply]⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩

theorem convex_image (g : Iso) (h : Convex ℝ U) : Convex ℝ (g '' U) :=
  h.affine_image g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap

theorem Patches.push (h : Patches M U) (g : Iso) : Patches M (g '' U) := by
  obtain ⟨m,V,he,hv,rfl⟩ := h
  rw [image_iUnion]
  exact ⟨m,_,he,fun i =>
    ⟨g.toHomeomorph.isClosedMap _ (hv i).1,convex_image g (hv i).2⟩,rfl⟩

theorem shrink_convex (c : ℂ) (t : ℝ) : Convex ℝ (shrink c t) := by
  have he : shrink c t =
      (IsometryEquiv.addRight (t • c)) '' ((1-t) • W) := by
    change _ = _ '' ((fun z : ℂ => (1-t) • z) '' W)
    rw [image_image]
    rfl
  rw [he]
  exact convex_image _ (wedge_convex.smul _)

theorem slice_convex (h : Convex ℝ U) (d : ℝ) (a : Fin 3) (m : ℤ) :
    Convex ℝ (slice d U a m) := by
  rintro x ⟨hx,h₁,h₂⟩ y ⟨hy,h₃,_⟩ u v hu hv he
  refine ⟨h hx hy hu hv he,Int.floor_eq_iff.mpr ?_,h₂⟩
  obtain ⟨h₄,h₅⟩ := Int.floor_eq_iff.mp h₁
  obtain ⟨h₆,h₇⟩ := Int.floor_eq_iff.mp h₃
  rw [mix_form (phase_form d) _ _ he]
  have h₈ := congrArg (fun x : ℝ => x * m) he
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₄ hu,mul_le_mul_of_nonneg_left h₆ hv]
  rcases hu.eq_or_lt with rfl|hu
  · rw [zero_add] at he
    simpa [he] using h₇
  linarith [mul_lt_mul_of_pos_left h₅ hu,mul_le_mul_of_nonneg_left h₇.le hv]

theorem Room.count (h : Room (delta b) c r t) (a : Fin 3) (hn : (delta b)⁻¹ < N) :
    Patches (14*N) (trim (prototype b c t a)) := by
  let V : Packet × Indices N → Set ℂ :=
    fun p => part (delta b) p.1 '' slice (delta b) (shrink c t) a p.2.val
  have he : prototype b c t a = ⋃ p, V p := by
    rw [prototype,gathered,occupied,stripe_eq h.positive hn h.subset,iUnion_prod']
    simp only [image_iUnion,V]
  have hc : ∀ p, Cut (V p) := fun _ =>
    Transport.Tight.cut_image (slice_cut (shrink_cut _ h.upper) _ _ _) _
  rw [he,trim_union hc]
  apply patches_of
  · rw [Fintype.card_prod,packet_card,indices_card]
    omega
  · intro p
    refine ⟨isClosed_closure,Convex.closure (Convex.interior ?_)⟩
    exact convex_image _ (slice_convex (shrink_convex _ _) _ _ _)

end Ngon.Six.Seven
