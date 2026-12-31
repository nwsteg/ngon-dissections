import RegThree.Exterior

/-!
# From a finite polygonal tiling to endpoint equations

Use the probe and endpoint definitions of RegThree.Jump for a general
finite family. Components of a region need not be connected.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Set Filter Complex AddMonoidAlgebra

variable {I : Type*} {P : I → Set ℂ} {T : Set ℂ}

structure Tiling (T : Set ℂ) (P : I → Set ℂ) : Prop where
  regions : ∀ i, Region (P i)
  whole : (⋃ i, P i) = T
  disjoint : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))

theorem Tiling.image (h : Tiling T P) (g : Iso) :
    Tiling (g '' T) (fun i => g '' P i) := by
  refine ⟨fun i => (h.regions i).image g, by rw [← image_iUnion, h.whole], ?_⟩
  intro i j hn
  rw [← iso_int, ← iso_int, disjoint_image_iff g.injective]
  exact h.disjoint hn

variable [Fintype I]

theorem Tiling.count (h : Tiling T P) {d e : ℂ} (z : ℂ) (hne : (e/d).im ≠ 0) :
    ∑ i, bit (Touch (P i) z d e) = bit (Touch T z d e) := by
  have he : Touch T z d e ↔ ∃ i, Touch (P i) z d e := by
    simp only [← h.whole, Touch, mem_iUnion, frequently_exists]
  by_cases h₁ : Touch T z d e
  · obtain ⟨i,hi⟩ := he.mp h₁
    rw [bit_true h₁, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), bit_true hi]
    intro j _ hji
    apply bit_false
    intro hj
    obtain ⟨w,hw,hw'⟩ := (((h.regions j).inside hne hj).and
      ((h.regions i).inside hne hi)).exists
    exact disjoint_left.mp (h.disjoint hji) hw hw'
  · rw [bit_false h₁]
    exact Finset.sum_eq_zero fun i _ => bit_false (fun hi => h₁ (he.mpr ⟨i,hi⟩))

theorem Tiling.starts (h : Tiling T P) {d : ℂ} (z : ℂ) (hd : d ≠ 0) :
    ∑ i, jump (P i) z d = jump T z d := by
  unfold jump
  rw [Finset.sum_sub_distrib, h.count z (left_ne hd), h.count z (right_ne hd)]

theorem Tiling.ends (h : Tiling T P) {d : ℂ} (z : ℂ) (hd : d ≠ 0) :
    ∑ i, tip (P i) z d = tip T z d := by
  unfold tip
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, h.starts z hd, h.starts z (neg_ne_zero.mpr hd)]

theorem Tiling.equations {n : ℕ} {y : ℂ} (hn : 5 ≤ n)
    (hy : ‖y‖ = 1) (hb : Body (frame n y)) (s : I → ℂ)
    (hp : ∀ i, Region (P i))
    (h : Tiling (frame n y) (fun i => shift (s i) (P i))) (j : ℕ) :
    ∑ i, X (s i) * tips (P i) (rayDir n j) = row n (root n) 0 j y := by
  have hd := rayDir_ne hn j
  apply AddMonoidAlgebra.ext
  ext z
  have ht := tip_frame (o := 0) hn hy hb j z
  rw [mul_zero, shift_zero] at ht
  rw [← ht, ← h.ends z hd, coeff_sum]
  change FunLike.evalAddMonoidHom (ℂ →₀ ℤ) z _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (X (s i) * tips (P i) (rayDir n j)).coeff z = _
  rw [shift_coeff, (hp i).coeff hd, tip_shift]

end Ngon.Six.Views
