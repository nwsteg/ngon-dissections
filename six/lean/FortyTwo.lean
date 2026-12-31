import StripeShift

/-!
# Packing all 42 positions of one striped patch

Distinct centred directions land in disjoint triangular interiors.
For a common direction, the affine stripe coordinate prevents collision.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Transport (Cut)
open OddFour (Form Rule)
open scoped Classical

abbrev Address := Label × Fin 3

def cell (d : ℝ) (p : Address) :=
  ((advance (-d) p.2.val).trans (advance d p.1.2.val)).trans (Views.mirror p.1.1)

def direction (p : Address) : Label := (p.1.1,roll (p.1.2.val+p.2.val))

theorem cell_at (d : ℝ) (s : Bool) (i : Fin 7) (j : Fin 3) (x : ℂ) :
    cell d ((s,i),j) x =
      Views.mirror s (advance d (roll (i.val+j.val)).val (x+shift d j)) :=
  congrArg (Views.mirror s) (double_turns d i j x)

theorem close_tile {d : ℝ} (hd : 0 < d) (p : Address) (x : ℂ) :
    dist (cell d p x) (tile (direction p) x) ≤ 8*d := by
  obtain ⟨⟨s,i⟩,j⟩ := p
  change dist (Views.mirror s (advance d i.val (advance (-d) j.val x)))
    (Views.mirror s (wind (roll (i.val+j.val)) x)) ≤ _
  rw [IsometryEquiv.dist_eq,wind_at]
  exact double_bound hd i j x

variable {d t r : ℝ} {c : ℂ}

structure Room (d : ℝ) (c : ℂ) (r t : ℝ) : Prop where
  positive : 0 < d
  disk : ball c r ⊆ interior W
  lower : 0 < t
  upper : t < 1
  space : 8*d < t*r

theorem Room.subset (h : Room d c r t) : shrink c t ⊆ P := by
  intro x hx
  exact wedge_in (interior_subset (shrink_room h.disk h.lower h.upper hx (by
    rw [sub_self,norm_zero]
    linarith [h.positive,h.space])))

theorem Room.fits (h : Room d c r t) (a : Fin 3) (p : Address)
    {x : ℂ} (hx : x ∈ stripe d (shrink c t) a) :
    cell d p x ∈ tile (direction p) '' interior W := by
  let m := tile (direction p)
  refine ⟨m.symm (cell d p x),?_,m.apply_symm_apply _⟩
  apply shrink_room h.disk h.lower h.upper hx.1
  rw [← dist_eq_norm,← m.dist_eq,IsometryEquiv.apply_symm_apply]
  exact (close_tile h.positive p x).trans_lt h.space

theorem along_direction {U : Set ℂ} {a : Fin 3} (hd : 0 < d) {p q : Address}
    {x y : ℂ} (hx : x ∈ stripe d U a) (hy : y ∈ stripe d U a)
    (he : cell d p x = cell d q y) (hq : direction p = direction q) : p = q := by
  obtain ⟨⟨s,i⟩,j⟩ := p
  obtain ⟨⟨s',i'⟩,j'⟩ := q
  obtain ⟨rfl,hk⟩ := Prod.mk.inj hq
  rw [cell_at,cell_at,hk] at he
  have hh := stripe_distinct hd hx hy ((advance d _).injective ((Views.mirror _).injective he))
  subst j'
  have hi : i = i' := by
    have h := congrArg Fin.val hk
    simp only [roll] at h
    omega
  rw [hi]

theorem Room.packs (h : Room d c r t) (a : Fin 3) :
    Pack (cell d) (stripe d (shrink c t) a) := by
  refine ⟨cut_meas (stripe_cut h.positive h.subset (shrink_cut _ h.upper) a),?_,?_⟩
  · rintro p _ ⟨x,hx,rfl⟩
    exact tile_in _ (image_mono interior_subset (h.fits a p hx))
  · apply disjoint_by_points
    intro p q x y hx hy he
    refine along_direction h.positive hx hy he ?_
    by_contra hne
    have hw := h.fits a p hx
    rw [he] at hw
    exact disjoint_left.mp (tile_disjoint _ _ hne) hw (h.fits a q hy)

end Ngon.Six.Seven
