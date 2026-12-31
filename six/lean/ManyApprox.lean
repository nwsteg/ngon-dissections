import ManyPack
import ManyPeriod

/-!
# Nearly filling a dihedrally symmetric target with 2r ordinary copies

The quantifiers are uniform in the centre. Every sufficiently small
centre off the mirror axis works. No denominator is required for the
height, and the angular step remains 2π/n.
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

variable {n r L : ℕ} {P W K : Set ℂ} {a : ℂ} {ε t : ℝ}

def Fits (n r : ℕ) (P : Set ℂ) (a : ℂ) (ε : ℝ) :=
  ∃ U, Packing (place n r a) P U ∧ (1-ε) * area P < 2*r*area U

structure Range (n r : ℕ) : Prop where
  order : 1 < n
  moves : 2 ≤ r
  available : 2*r-3 ≤ n.totient

theorem Range.size (h : Range n r) : 2*r ≤ n+2 := by
  have hh := Nat.totient_lt n h.order
  have hm := h.available
  omega

theorem Range.pos (h : Range n r) : 0 < n := Nat.zero_lt_of_lt h.order

theorem Range.layout (h : Range n r) (hl : 2 < L) (ha : conj a ≠ a)
    (hs : Space n a P W K) : ∃ x, Layout n r L a x P W K := by
  obtain ⟨x,hx⟩ := tune h.pos h.moves hl h.available (primitive h.pos) (gap_nonzero h.order ha)
  exact ⟨x,hs,h.size,hl,hx⟩

theorem parameters (he : 0 < ε) :
    ∃ (t : ℝ) (L : ℕ), 0 < t ∧ t < 1 ∧ 2 < L ∧ (1-ε) < (1-2/L)*(1-t)^2 := by
  let t := min (ε/4) (1/4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have hh : t ≤ 1/4 := min_le_right _ _
  have hε : t ≤ ε/4 := min_le_left _ _
  obtain ⟨L,hL⟩ := exists_nat_gt (2/t)
  have h₀ : (2:ℝ) < L :=
    (show 2 < 2/t from (lt_div_iff₀ ht).mpr (by linarith)).trans hL
  have hl : 2/(L:ℝ) < t := by
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < L),mul_comm]
    exact (div_lt_iff₀ ht).mp hL
  refine ⟨t,L,ht,by linarith,by exact_mod_cast h₀,?_⟩
  have h₁ : 0 < 1-2/(L:ℝ) := by linarith
  have h₂ : 0 < 1-2*t := by linarith
  calc
    _ < (1-t)*(1-2*t) := by nlinarith
    _ ≤ (1-2/(L:ℝ))*(1-t)^2 :=
      mul_le_mul (by linarith) (by nlinarith) h₂.le h₁.le

theorem Host.near (h : Host n P) (hc : Range n r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, conj a ≠ a → ‖a‖ < δ →
      Least (place n r a) n ∧ Fits n r P a ε := by
  obtain ⟨t,L,ht,ht',hl,he'⟩ := parameters he
  obtain ⟨u,hu⟩ := direction n
  obtain ⟨c,s,hs,hd⟩ := h.room hc.pos hu
  refine ⟨t*s/4,by positivity,?_⟩
  intro a ha ha'
  have hb := h.space hd ht ht' (by linarith : 4*‖a‖ < t*s)
  obtain ⟨x,hx⟩ := hc.layout hl ha hb
  have hw := h.enough hc.pos hu c t
  have hp := (mul_pos (sq_pos_of_pos (sub_pos.mpr ht')) h.positive).trans_le hw
  have hk := pos_of_mul_pos_right hp (by positivity)
  obtain ⟨U,hU,hh⟩ := hx.pack h (by have := hc.moves; omega) hc.pos hk
  refine ⟨period hc.pos hc.moves a,U,hU,?_⟩
  have hL : (2:ℝ) < L := by exact_mod_cast hl
  have h₀ : 0 < 1-2/(L:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hL)
  exact (mul_lt_mul_of_pos_right he' h.positive).trans_le
    ((by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw h₀.le :
      (1-2/(L:ℝ))*(1-t)^2*area P ≤ _).trans hh)

end Ngon.Six.Many
