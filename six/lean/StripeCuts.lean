import WedgeRoom

/-!
# A three-colouring by parallel strips

Coordinates at the boundary use the floor convention. Only finitely
many strips meet the unit disk. The explicit bound will also control
the number of convex patches.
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

def phase (d : ℝ) (z : ℂ) := (D*z).re / (2*d*G)

def stripe (d : ℝ) (U : Set ℂ) (j : Fin 3) :=
  {z ∈ U | ⌊phase d z⌋ % 3 = (j.val : ℤ)}

def slice (d : ℝ) (U : Set ℂ) (j : Fin 3) (m : ℤ) :=
  {z ∈ U | ⌊phase d z⌋ = m ∧ m % 3 = (j.val : ℤ)}

abbrev Indices (N : ℕ) := ↥(Finset.Ico (-(N:ℤ)) (N:ℤ))

variable {d : ℝ} {U : Set ℂ} {j : Fin 3} {N : ℕ}

theorem phase_form (d : ℝ) : Form (phase d) := by
  refine ⟨D.re/(2*d*G),-D.im/(2*d*G),0,fun z => ?_⟩
  rw [phase,mul_re]
  ring

theorem phase_size (hd : 0 < d) {z : ℂ} (hz : z ∈ P) :
    |phase d z| ≤ d⁻¹ := by
  have hw : d ≤ |2*d*G| := by
    rw [abs_of_neg (show 2*d*G < 0 by nlinarith [leftward])]
    nlinarith [leftward]
  unfold phase
  rw [abs_div]
  have he : |(D*z).re| ≤ 1 := by
    have h := abs_re_le_norm (D*z)
    rw [norm_mul,unit,one_mul] at h
    exact h.trans (OddFour.body_size hz)
  rw [← one_div]
  exact div_le_div₀ (by norm_num) he hd hw

theorem in_range (hd : 0 < d) (hn : d⁻¹ < N) {z : ℂ} (hz : z ∈ P) :
    ⌊phase d z⌋ ∈ Finset.Ico (-(N:ℤ)) (N:ℤ) := by
  have h := abs_lt.mp ((phase_size hd hz).trans_lt hn)
  rw [Finset.mem_Ico,Int.le_floor,Int.floor_lt,Int.cast_neg,Int.cast_natCast]
  exact ⟨h.1.le,h.2⟩

theorem stripe_eq (hd : 0 < d) (hn : d⁻¹ < N) (hu : U ⊆ P) (j : Fin 3) :
    stripe d U j = ⋃ m : Indices N, slice d U j m.val := by
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨hz,he⟩
    exact ⟨⟨_,in_range hd hn (hu hz)⟩,hz,rfl,he⟩
  · rintro ⟨m,hz,he,hm⟩
    exact ⟨hz,he ▸ hm⟩

theorem indices_card (N : ℕ) : Fintype.card (Indices N) = 2*N := by
  unfold Indices
  rw [Fintype.card_coe,Int.card_Ico]
  omega

theorem slice_cut (h : Cut U) (d : ℝ) (j : Fin 3) (m : ℤ) :
    Cut (slice d U j m) := by
  have hf : Rule fun z => ⌊phase d z⌋ = m :=
    ((Rule.le (Form.const (m:ℝ)) (phase_form d)).both
      ((Rule.lt ((Form.const ((m:ℝ)+1)).sub (phase_form d))).congr
        (q := fun z => phase d z < (m:ℝ)+1) (fun _ => sub_pos))).congr
        fun _ => Int.floor_eq_iff.symm
  exact h.both (hf.both (Rule.const _))

theorem stripe_cut (hd : 0 < d) (hu : U ⊆ P) (h : Cut U) (j : Fin 3) :
    Cut (stripe d U j) := by
  obtain ⟨N,hn⟩ := exists_nat_gt (d⁻¹)
  rw [stripe_eq hd hn hu]
  exact cut_iUnion (fun _ => slice_cut h d j _)

theorem stripe_large (d : ℝ) (U : Set ℂ) :
    ∃ j : Fin 3, area U ≤ 3 * area (stripe d U j) := by
  have he : U = ⋃ j, stripe d U j := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro hz
      exact ⟨⟨(⌊phase d z⌋ % 3).toNat,by omega⟩,hz,Int.toNat_of_nonneg (by omega) |>.symm⟩
    · rintro ⟨j,hz,_⟩
      exact hz
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun k => area (stripe d U k))
    Finset.univ_nonempty
  refine ⟨j,?_⟩
  conv_lhs => rw [he]
  refine (measureReal_iUnion_fintype_le (μ := volume) (stripe d U)).trans ?_
  refine (Finset.sum_le_sum hj).trans ?_
  simp

end Ngon.Six.Seven
