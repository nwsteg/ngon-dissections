import Buckets

/-!
# Choosing a single offset by a finite average

For each packet and each retained slot a full period visits every
point. Some common offset retains at least the average total area.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory RegThree
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)

variable {U : Set ℂ} {n r L : ℕ}

theorem Patch.selected_area (h : Patch U) (x : ℂ) (hr : 0 < r) (L : ℕ) (d : ℤ) (i : Fin n) :
    area (select x U r L d i) =
    ∑ u : Fin (L-2), area (Many.bucket x U (r*L) (tag n r L i.val d + u.val)) := by
  exact measureReal_iUnion_fintype (μ := volume) (buckets_disjoint x U hr L _)
    (fun _ => cut_meas (h.bucket x (r*L) _).cut) (fun _ => (h.bucket x (r*L) _).finite)

theorem Patch.average_row (h : Patch U) (x : ℂ) (hr : 0 < r) (hl : 2 < L) (i : Fin n) :
    ((L:ℝ)-2)*area U ≤ ∑ d : Fin (r*L), area (select x U r L d.val i) := by
  simp only [h.selected_area x hr]
  rw [Finset.sum_comm]
  have ht (u : Fin (L-2)) := sum_one x U (Nat.mul_pos hr (by omega : 0 < L))
    ((L:ℤ)*start n r i.val + u.val)
  simp only [← add_assoc] at ht
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun u _ => ht u)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hl.le,Nat.cast_ofNat] at hh
  exact hh

theorem Patch.offset (h : Patch U) (x : ℂ) (hr : 0 < r) (hl : 2 < L) (n : ℕ) :
    ∃ d : ℤ, (1-2/(L:ℝ))*n*area U ≤ r * ∑ i : Fin n, area (select x U r L d i) := by
  have hp : 0 < r*L := Nat.mul_pos hr (by omega)
  let : NeZero (r*L) := ⟨hp.ne'⟩
  let score := fun d : Fin (r*L) => ∑ i : Fin n, area (select x U r L d.val i)
  obtain ⟨d,_,hd⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  have h₁ := Finset.sum_le_sum hd
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    h.average_row (n := n) x hr hl i)
  rw [Finset.sum_comm] at h₂
  have hh := h₂.trans h₁
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,
    Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul] at hh
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨d.val,?_⟩
  change _ ≤ (r:ℝ) * score d
  field_simp
  linarith

end Ngon.Six.Many
