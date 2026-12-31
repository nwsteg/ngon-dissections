import BoundaryArea

/-!
# Fourteen fundamental triangles

Label a triangle by a rotation followed by a possible reflection.
We need only their disjoint interiors and a lower area bound for
one of them.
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
open scoped Classical
open Transport (Cut sector ink half_sum)
open OddFour (Form Rule)
open Pentagon (complexToPlane)

abbrev Label := Bool × Fin 7

def W := (sector (0 : Fin 7)).tri

theorem wedge_cut : Cut W := by
  let L := sector (0 : Fin 7)
  have hh : Rule fun z => L.r z + L.s z < 3 :=
    (Rule.lt ((Form.const 3).sub (L.hr.add L.hs))).congr (fun _ => sub_pos)
  exact (Rule.le (.const _) L.hr).both ((Rule.le (.const _) L.hs).both hh)

theorem wedge_convex : Convex ℝ W := by
  let L := sector (0 : Fin 7)
  intro x hx y hy u v hu hv he
  obtain ⟨h₁,h₂,h₃⟩ :=
    (show 0 ≤ L.r x ∧ 0 ≤ L.s x ∧ L.r x + L.s x < 3 from hx)
  obtain ⟨h₄,h₅,h₆⟩ :=
    (show 0 ≤ L.r y ∧ 0 ≤ L.s y ∧ L.r y + L.s y < 3 from hy)
  change 0 ≤ L.r _ ∧ 0 ≤ L.s _ ∧ L.r _ + L.s _ < 3
  rw [mix_form L.hr _ _ he,mix_form L.hs _ _ he]
  refine ⟨add_nonneg (mul_nonneg hu h₁) (mul_nonneg hv h₄),
    add_nonneg (mul_nonneg hu h₂) (mul_nonneg hv h₅),?_⟩
  rcases hu.eq_or_lt with rfl|hu
  · rw [zero_add] at he
    simpa [he] using h₆
  linarith [mul_lt_mul_of_pos_left h₃ hu,mul_le_mul_of_nonneg_left h₆.le hv]

theorem wedge_in : W ⊆ P := Transport.sector_subset (by decide : 3 ≤ 7) _

def wind (i : Fin 7) : Iso := Views.revolve 0 (i.val * angle 7)

theorem wind_at (i : Fin 7) (x : ℂ) : wind i x = D^i.val * x := by
  change arc 0 _ _ = _
  have he : circle (i.val * angle 7) = D^i.val := by
    rw [D,OddFour.root_pow,circle,angle]
    norm_num
    ring_nf
  rw [arc,he,zero_add,sub_zero]

theorem wind_plane (i : Fin 7) (x : ℂ) :
    complexToPlane (wind i x) = RegularDissection.spin i (complexToPlane x) := by
  rw [wind_at,RegularDissection.spin_complex,D]

theorem wind_undo (i : Fin 7) (x : ℂ) : wind (-i) (wind i x) = x := by
  apply complexToPlane.injective
  rw [wind_plane,wind_plane,RegularDissection.spin_neg_spin]

theorem rewind (i : Fin 7) (x : ℂ) : (wind i).symm x = wind (-i) x := by
  rw [← wind_undo i ((wind i).symm x),IsometryEquiv.apply_symm_apply]

def tile (j : Label) := (wind j.2).trans (Views.mirror j.1)

theorem tile_at (s : Bool) (i : Fin 7) (x : ℂ) :
    tile (s,i) x = if s then conj (D^i.val*x) else D^i.val*x := by
  rw [← wind_at]
  cases s <;> rfl

theorem inv_tile (s : Bool) (i : Fin 7) (x : ℂ) :
    (tile (s,i)).symm x = wind (-i) (if s then conj x else x) := by
  rw [← rewind]
  cases s <;> rfl

theorem rotated_wedge (i : Fin 7) (x : ℂ) :
    wind i x ∈ W ↔ x ∈ (sector i).tri := by
  simp only [W,Transport.sector_iff,RegularDissection.spin_zero,wind_plane]

theorem tile_in (j : Label) : tile j '' W ⊆ P := by
  obtain ⟨s,i⟩ := j
  rintro _ ⟨z,hz,rfl⟩
  have hm := rotate (wedge_in hz) i.val
  rw [tile_at]
  split
  · exact mirrored.mpr hm
  · exact hm

theorem tile_value (s : Bool) (x : ℂ) :
    (∑ i : Fin 7, ink (tile (s,i) '' W) x) = half_sum 7 (if s then conj x else x) := by
  rw [half_sum,Finset.sum_apply]
  have he (i : Fin 7) :
      ink (tile (s,i) '' W) x = ink (sector (-i)).tri (if s then conj x else x) := by
    rw [iso_image]
    unfold ink
    apply if_congr _ rfl rfl
    rw [mem_preimage,inv_tile,rotated_wedge]
  simp only [he]
  exact Equiv.sum_comp (Equiv.neg (Fin 7)) (fun i =>
    ink (sector i).tri (if s then conj x else x))

theorem tile_generic :
    ∀ᶠ x in residual ℂ, ∑ j, ink (tile j '' W) x = ink P x := by
  filter_upwards [Transport.half_cover (by decide : 3 ≤ 7)] with x hx
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm,tile_value,tile_value]
  exact hx

end Ngon.Six.Seven
