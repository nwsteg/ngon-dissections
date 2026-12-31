import TriangleCut

/-!
# Filling an affine triangle with signed triples
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P U V W : Set ℂ} {b : ℝ} {q : ℕ} {v w : ℂ} {L : Axes}

/-- The only two local operations needed for a triangular fill. -/
structure Exchange (P : Set ℂ) (b : ℝ) (q : ℕ) : Prop where
  slide : ∀ {t : ℂ} {U : Set ℂ}, Shift b (angle q) t → Cut U → U ⊆ P →
    (fun z => z+t) '' U ⊆ P → Legal P b (angle q) (ink U - ink ((fun z => z+t) '' U))
  copy : ∀ {U : Set ℂ}, Cut U → U ⊆ P → Legal P b (angle q) (thrice (ink U))

theorem Exchange.three_translates (ex : Exchange P b q)
    (hu : Cut U) (hv : Cut V) (hU : U ⊆ P) (hV : V ⊆ P) (hW : W ⊆ P)
    (hx : Shift b (angle q) v) (hy : Shift b (angle q) w)
    (he : (fun z => z+v) '' U = V) (he' : (fun z => z+w) '' V = W) :
    Legal P b (angle q) (ink U + ink V + ink W) := by
  have p := ex.slide hx hu hU (he.subset.trans hV)
  have r := ex.slide hy hv hV (he'.subset.trans hW)
  rw [he] at p
  rw [he'] at r
  have g := ex.copy hu hU
  convert ((g.sub p).sub p).sub r using 1
  unfold thrice
  abel

theorem Exchange.triangle (ex : Exchange P b q)
    (hx : Shift b (angle q) v) (hy : Shift b (angle q) w)
    (hv : L.acts v 1 0) (hw : L.acts w 0 1) (ht : L.tri ⊆ P) :
    Legal P b (angle q) (ink L.tri) := by
  have hd := hw.sub hv
  have hp (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : i+j ≤ 1) : L.box i j ⊆ P :=
    (L.box_subset hi hj hs).trans ht
  have hr (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : i+j ≤ 2) : L.cap i j ⊆ P :=
    (L.cap_subset hi hj hs).trans ht
  rw [L.partition]
  refine Legal.add ?_ ?_
  · exact ex.three_translates (L.box_cut ..) (L.box_cut ..)
      (hp 0 0 (by norm_num) (by norm_num) (by norm_num))
      (hp 1 0 (by norm_num) (by norm_num) (by norm_num))
      (hp 0 1 (by norm_num) (by norm_num) (by norm_num))
      hx (hy.sub hx)
      (by simpa using Axes.box_image hv 0 0) (by norm_num [Axes.box_image hd])
  · exact ex.three_translates (L.cap_cut ..) (L.cap_cut ..)
      (hr 2 0 (by norm_num) (by norm_num) (by norm_num))
      (hr 1 1 (by norm_num) (by norm_num) (by norm_num))
      (hr 0 2 (by norm_num) (by norm_num) (by norm_num))
      (hy.sub hx) (hy.sub hx)
      (by norm_num [Axes.cap_image hd]) (by norm_num [Axes.cap_image hd])

theorem legal_triangle (H : Region P) (hb : Allowed b) (hq : Order q) (h : Small (angle q))
    (hx : Shift b (angle q) v) (hy : Shift b (angle q) w)
    (hv : L.acts v 1 0) (hw : L.acts w 0 1) (ht : L.tri ⊆ P) :
    Legal P b (angle q) (ink L.tri) :=
  Exchange.triangle ⟨translate H hb h,three_copies H hb hq h⟩ hx hy hv hw ht

end Ngon.Six.Transport
