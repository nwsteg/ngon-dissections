import ShrinkHost
import Ordinary

/-!
# Ordinary polygonal packings of a general symmetric target
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory
open RegThree (Iso Region)
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)
open Views (mirror revolve)
open Transport (circle primitive)

open Seven (area_le trim trim_region generic_trim trim_image trim_sub)

structure Packing {r : ℕ} (g : Index r → Iso) (P U : Set ℂ) : Prop where
  polygonal : Region U
  thick : (interior U).Nonempty
  inside : ∀ i, g i '' U ⊆ P
  separate : Pairwise (fun i j => Disjoint (interior (g i '' U)) (interior (g j '' U)))

variable {n r L : ℕ} {P W K U : Set ℂ} {a x : ℂ} {g : Index r → Iso}

theorem Host.trim_size (h : Host n P) (hc : Cut U) (hu : U ⊆ P) :
    area (trim U) = area U := by
  have hh := interior_size hc (h.finite_sub hu)
  refine le_antisymm (le_trans ?_ (h.closure_size hc hu).le) ?_
  · exact area_le trim_sub (h.finite_sub (closure_minimal hu h.closed))
  · rw [← hh]
    exact area_le subset_closure (h.finite_sub (trim_sub.trans (closure_minimal hu h.closed)))

theorem Host.close_up (h : Host n P) (hc : Cut U) (hu : U ⊆ P)
    (hp : 0 < area U) (hi : ∀ i, g i '' U ⊆ P)
    (hd : Pairwise (fun i j => Disjoint (g i '' U) (g j '' U))) :
    Packing g P (trim U) := by
  have he : (interior U).Nonempty := by
    rw [← interior_size hc (h.finite_sub hu)] at hp
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hp
    simp [area] at hp
  refine ⟨trim_region hc h.compact hu he,
    he.mono (interior_maximal subset_closure isOpen_interior),fun i => ?_,?_⟩
  · rw [trim_image]
    exact trim_sub.trans (closure_minimal (hi i) h.closed)
  intro i j hne
  rw [trim_image,trim_image]
  by_contra hh
  have ha := ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr hh)
  have hx := (generic_trim (Transport.Tight.cut_image hc (g i))).and
    (generic_trim (Transport.Tight.cut_image hc (g j)))
  obtain ⟨z,hz,hzi,hzj⟩ := (dense_of_mem_residual hx).exists_mem_open
    (isOpen_interior.inter isOpen_interior) ha
  exact disjoint_left.mp (hd hne) (hz.1.mp (interior_subset hzi))
    (hz.2.mp (interior_subset hzj))

theorem place_zero (n : ℕ) (hr : 0 < r) (a z : ℂ) :
    place n r a (base hr) z = z := wheel_zero _ _ _

theorem Layout.subset (h : Layout n r L a x P W K) (hr : 0 < r) (d : ℤ) :
    group a x K n r L d ⊆ P :=
  fun _ hz => h.inside d (base hr) ⟨_,hz,place_zero _ _ _ _⟩

theorem Layout.closed_pack (h : Layout n r L a x P W K) (hh : Host n P)
    (hr : 0 < r) (d : ℤ) (hp : 0 < area (group a x K n r L d)) :
    Packing (place n r a) P (trim (group a x K n r L d)) :=
  hh.close_up (h.group_cut _ _ _ _) (h.subset hr d) hp (h.inside d) (h.separate d)

theorem Layout.pack (h : Layout n r L a x P W K) (hh : Host n P)
    (hr : 0 < r) (hn : 0 < n) (hp : 0 < area K) :
    ∃ U, Packing (place n r a) P U ∧
      (1-2/(L:ℝ)) * (2*n*area K) ≤ 2*r*area U := by
  obtain ⟨d,hd⟩ := h.source.offset x hr h.length n
  rw [← h.group_area hr] at hd
  have hL : 2 < (L:ℝ) := by exact_mod_cast h.length
  have hv : 0 < 1-2/(L:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hL)
  have hf := (show 0 < (1-2/(L:ℝ))*n*area K by positivity).trans_le hd
  have hg := pos_of_mul_pos_right hf (Nat.cast_nonneg _)
  refine ⟨_,h.closed_pack hh hr d hg,?_⟩
  rw [hh.trim_size (h.group_cut _ _ _ _) (h.subset hr d)]
  linarith

end Ngon.Six.Many
