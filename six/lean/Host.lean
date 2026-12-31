import SectorChoice
import PacketProof

/-!
# Fundamental area for a symmetric convex polygon

Choose the point of largest score in each generic orbit, or the
smallest. Here we use the minimum. Strict inequalities remove only
ties on finitely many lines.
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

open Filter
open Seven (area_le area_zero area_union_le cut_null)

structure Host (n : ℕ) (P : Set ℂ) : Prop extends Patch P where
  convex : Convex ℝ P
  closed : IsClosed P
  positive : 0 < area P
  symm : ∀ i : Index n, tile i '' P ⊆ P

variable {P U V : Set ℂ} {n : ℕ} {u : ℂ}

theorem Host.compact (h : Host n P) : IsCompact P :=
  (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset h.closed fun z hz => by
    rw [mem_closedBall,dist_zero_right]
    exact h.norm _ hz

theorem Host.finite_sub (h : Host n P) (hu : U ⊆ P) : volume U ≠ ⊤ :=
  ((measure_mono hu).trans_lt h.compact.measure_lt_top).ne

theorem interior_size (hc : Cut U) (hu : volume U ≠ ⊤) :
    area (interior U) = area U := by
  refine le_antisymm (area_le interior_subset hu) ?_
  have he : volume (interior U ∪ frontier U) ≠ ⊤ := by
    refine ((measure_union_le _ _).trans_lt ?_).ne
    rw [cut_null hc,add_zero]
    exact (measure_mono interior_subset).trans_lt (lt_top_iff_ne_top.mpr hu)
  have hh := (area_le (show U ⊆ interior U ∪ frontier U by
    rw [← closure_eq_interior_union_frontier]; exact subset_closure) he).trans (area_union_le _ _)
  rwa [area_zero (cut_null hc),add_zero] at hh

theorem Host.closure_size (h : Host n P) (hc : Cut U) (hu : U ⊆ P) :
    area (closure U) = area U := by
  refine le_antisymm ?_
    (area_le subset_closure (h.finite_sub (closure_minimal hu h.closed)))
  rw [closure_eq_self_union_frontier]
  have hh := area_union_le U (frontier U)
  rwa [area_zero (cut_null hc),add_zero] at hh

theorem Host.covers (h : Host n P) (hn : 0 < n) (hu : Generic n u) :
    ∀ᶠ z in residual ℂ, z ∈ P → z ∈ ⋃ i : Index n, tile i '' sectorSet P n u := by
  filter_upwards [hu] with z hz
  intro hp
  have hne : (Finset.univ : Finset (Index n)).Nonempty := ⟨base hn,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i => phase u (tile i z)) hne
  obtain ⟨k,hk⟩ := inverse_tile i
  refine mem_iUnion.mpr ⟨k,tile i z,⟨h.symm i ⟨z,hp,rfl⟩,?_⟩,?_⟩
  · rintro j ⟨w,hw⟩
    obtain ⟨l,hl⟩ := combine_tiles j i
    rw [hl]
    apply lt_of_le_of_ne (hi l (Finset.mem_univ l))
    intro he
    have he' : i = l := hz he
    subst l
    have hh := hl ((tile i).symm w)
    rw [IsometryEquiv.apply_symm_apply] at hh
    exact hw hh
  · rw [hk,IsometryEquiv.symm_apply_apply]

theorem Host.sector_patch (h : Host n P) (u : ℂ) : Patch (sectorSet P n u) :=
  h.sub (tested n u h.cut) fun _ hz => hz.1

theorem Host.sector_in (h : Host n P) (u : ℂ) (i : Index n) :
    tile i '' sectorSet P n u ⊆ P :=
  (image_mono (show sectorSet P n u ⊆ P from fun _ hz => hz.1)).trans (h.symm i)

theorem Host.bound (h : Host n P) (hn : 0 < n) (hu : Generic n u) :
    area P ≤ 2 * n * area (sectorSet P n u) := by
  let W := sectorSet P n u
  let V := ⋃ i : Index n, tile i '' W
  have hw := h.sector_patch u
  have hin : V ⊆ P := iUnion_subset (h.sector_in u)
  have hc : Cut V := cut_iUnion fun _ => Transport.Tight.cut_image hw.cut _
  have he := area_le (Seven.dense_incl (h.covers hn hu))
    (h.finite_sub (closure_minimal hin h.closed))
  rw [interior_size h.cut h.finite,h.closure_size hc hin] at he
  refine he.trans ((measureReal_iUnion_fintype_le (μ := volume) (fun i : Index n =>
    tile i '' W)).trans ?_)
  change ∑ i : Index n, area (tile i '' sectorSet P n u) ≤ _
  simp only [fun i : Index n => iso_area (tile i) (cut_meas hw.cut),Finset.sum_const,
    Finset.card_univ,Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,le_refl]

theorem Host.room (h : Host n P) (hn : 0 < n) (hu : Generic n u) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ ball c r ⊆ interior (sectorSet P n u) := by
  have hw := h.sector_patch u
  have he := h.positive.trans_le (h.bound hn hu)
  rw [← interior_size hw.cut hw.finite] at he
  have hh : (interior (sectorSet P n u)).Nonempty := by
    by_contra hf
    rw [not_nonempty_iff_eq_empty.mp hf] at he
    simp [area] at he
  obtain ⟨c,hc⟩ := hh
  exact ⟨c,isOpen_iff.mp isOpen_interior c hc⟩

end Ngon.Six.Many
