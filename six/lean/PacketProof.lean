import PacketMap
import ChooseOffset

/-!
# Rigid copies do not overlap

After passing to one common sheet and undoing the same isometry,
a collision is ruled out by the stripe labels alone.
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

variable {n r L : ℕ} {a x : ℂ} {P K W : Set ℂ}

structure Space (n : ℕ) (a : ℂ) (P W K : Set ℂ) : Prop where
  source : Patch K
  cover : ∀ i : Index n, tile i '' W ⊆ P
  unique : ∀ i j : Index n, ∀ z ∈ W, ∀ w ∈ W, tile i z = tile j w → i = j
  buffer : ∀ z ∈ K, ∀ w, dist w z ≤ 4*‖a‖ → w ∈ W

structure Layout (n r L : ℕ) (a x : ℂ) (P W K : Set ℂ) : Prop extends Space n a P W K where
  size : 2*r ≤ n+2
  length : 2 < L
  precise : Tuned n r L (root n) (gap n a) x

def group (a x : ℂ) (K : Set ℂ) (n r L : ℕ) (d : ℤ) :=
  ⋃ i : Fin n, packet r a i '' select x K r L d i

variable {d : ℤ} {z w : ℂ} {i l : Fin n} {p q : Index r}

theorem Layout.within (h : Layout n r L a x P W K) (p : Index r)
    (hz : z ∈ select x K r L d i) :
    place n r a p (packet r a i z) ∈ tile (sheet i p) '' W := by
  let g := tile (sheet i p)
  refine ⟨g.symm _,h.buffer z (selected_in _ _ _ _ _ _ hz) _ ?_,g.apply_symm_apply _⟩
  rw [← g.dist_eq,IsometryEquiv.apply_symm_apply]
  exact nearby _ _ _ _

theorem Layout.inject (h : Layout n r L a x P W K)
    (hz : z ∈ select x K r L d i) (hw : w ∈ select x K r L d l)
    (he : place n r a p (packet r a i z) = place n r a q (packet r a l w)) :
    i = l ∧ p = q := by
  obtain ⟨y,hy,hy'⟩ := h.within p hz
  obtain ⟨u,hu,hu'⟩ := h.within q hw
  have hh := h.unique _ _ _ hy _ hu (hy'.trans (he.trans hu'.symm))
  have hs : (slot i p).1 = (slot l q).1 := congrArg (fun t : Index n => t.1) hh
  have hk : sector i (slot i p).2 = sector l (slot l q).2 := congrArg Prod.snd hh
  rw [normalized,normalized,hs,hh] at he
  have he' := (wheel n a _).injective ((mirror _).injective he)
  obtain ⟨rfl,hv⟩ := h.precise.distinct h.size h.length hz hw hk he'
  exact ⟨rfl,slot_inj i (Prod.ext hs hv)⟩

theorem Layout.inside (h : Layout n r L a x P W K) (d : ℤ) (p : Index r) :
    place n r a p '' group a x K n r L d ⊆ P := by
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
  exact h.cover _ (h.within p hz)

theorem Layout.separate (h : Layout n r L a x P W K) (d : ℤ) :
    Pairwise (fun p q => Disjoint
      (place n r a p '' group a x K n r L d) (place n r a q '' group a x K n r L d)) := by
  apply Seven.disjoint_by_points
  intro p q u y hu hy he
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hu
  obtain ⟨l,w,hw,rfl⟩ := mem_iUnion.mp hy
  exact (h.inject hz hw he).2

theorem Layout.parts (h : Layout n r L a x P W K) (d : ℤ) (hr : 0 < r) :
    Pairwise (fun i l : Fin n => Disjoint (packet r a i '' select x K r L d i)
      (packet r a l '' select x K r L d l)) := by
  intro i l hne
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  exact hne (h.inject hz hw (congrArg (place n r a (false,⟨0,hr⟩)) he.symm)).1

theorem Space.group_cut (h : Space n a P W K) (x : ℂ) (r L : ℕ) (d : ℤ) :
    Cut (group a x K n r L d) :=
  cut_iUnion fun i => Transport.Tight.cut_image (h.source.selected x r L d i).cut _

theorem Layout.group_area (h : Layout n r L a x P W K) (hr : 0 < r) (d : ℤ) :
    area (group a x K n r L d) = ∑ i : Fin n, area (select x K r L d i) := by
  have hh := h.source.selected x r L d (n := n)
  rw [area,group,measureReal_iUnion_fintype (h.parts d hr)
    (fun i => iso_measurable _ (cut_meas (hh i).cut))
    (fun i => by rw [Seven.iso_volume _ (cut_meas (hh i).cut)]; exact (hh i).finite)]
  exact Fintype.sum_congr _ _ fun i => iso_area _ (cut_meas (hh i).cut)

end Ngon.Six.Many
