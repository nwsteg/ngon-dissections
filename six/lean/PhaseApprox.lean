import WaveBound

/-!
# Simultaneous approximation of prescribed stripe offsets

This is the continuous Kronecker approximation theorem in the form
we need. It uses only the finite averaging lemmas above.
-/
noncomputable section
namespace Ngon.Six.Frequencies
open Set Complex
open Transport (circle circle_norm circle_add circle_zero circle_neg)
open scoped ComplexConjugate Classical

def loop (u : ℝ) := circle (2*Real.pi*u)

theorem loop_one (u : ℝ) : loop u = 1 ↔ ∃ m : ℤ, u = m := by
  rw [loop,circle,Complex.exp_eq_one_iff]
  have hn : (2*(Real.pi:ℂ)*I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  rw [ofReal_mul,ofReal_mul,ofReal_ofNat,show 2*(Real.pi:ℂ)*u*I =
    (u:ℂ) * (2*(Real.pi:ℂ)*I) by ring]
  exact exists_congr fun m => by
    rw [mul_left_inj' hn,← ofReal_intCast,ofReal_inj]

theorem loop_fract (u : ℝ) : loop (Int.fract u) = loop u := by
  have hh := (loop_one (⌊u⌋:ℝ)).mpr ⟨_,rfl⟩
  calc
    _ = loop (⌊u⌋:ℝ) * loop (Int.fract u) := by rw [hh,one_mul]
    _ = loop ((⌊u⌋:ℝ) + Int.fract u) := by rw [loop,loop,loop,mul_add,circle_add]
    _ = _ := by rw [Int.floor_add_fract]

theorem loop_near {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, ‖loop u - 1‖ < δ → ∃ m : ℤ, |u-m| < ε := by
  let η := min ε (1/3)
  have hp : 0 < η := lt_min he (by norm_num)
  have h₁ : η ≤ ε := min_le_left _ _
  have h₂ : η ≤ 1/3 := min_le_right _ _
  have hn : (Icc η (1-η)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hc : Continuous (fun v => ‖loop v - 1‖) := by unfold loop circle; fun_prop
  obtain ⟨x,⟨hl,hr⟩,hx⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  have h₃ : loop x ≠ 1 := by
    intro h
    obtain ⟨m,rfl⟩ := (loop_one _).mp h
    have ha : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
    have hb : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
    omega
  refine ⟨_,norm_pos_iff.mpr (sub_ne_zero.mpr h₃),?_⟩
  intro u hu
  by_cases h : Int.fract u < η
  · exact ⟨⌊u⌋,by rw [Int.self_sub_floor,abs_of_nonneg (Int.fract_nonneg u)]; exact h.trans_le h₁⟩
  have hh : 1-η < Int.fract u := by
    by_contra! hh
    have hw := hx (show Int.fract u ∈ Icc η (1-η) from ⟨le_of_not_gt h,hh⟩)
    change ‖loop x - 1‖ ≤ ‖loop (Int.fract u) - 1‖ at hw
    rw [loop_fract] at hw
    exact hu.not_ge hw
  refine ⟨⌊u⌋+1,?_⟩
  rw [Int.cast_add,Int.cast_one,← sub_sub,Int.self_sub_floor,abs_of_neg
    (sub_neg.mpr (Int.fract_lt_one u))]
  linarith

theorem approximate {n : ℕ} {w : Fin n → ℂ} (hw : Free w)
    (t : Fin n → ℝ) {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) :
    ∃ x : ℂ, ∀ j, ∃ m : ℤ, |(w j * x).re - t j - q * m| < ε := by
  obtain ⟨δ,hδ,h⟩ := loop_near (div_pos he hq)
  obtain ⟨u,hu⟩ := phase_fit hw (fun j => 2*Real.pi*t j/q) hδ
  let a := q/(2*Real.pi)
  refine ⟨(a:ℂ)*u,?_⟩
  intro j
  have hh : ‖loop ((a*(w j*u).re - t j)/q) - 1‖ < δ := by
    have hs : 2*Real.pi*((a*(w j*u).re - t j)/q) = (w j*u).re - 2*Real.pi*t j/q := by
      unfold a
      have hp := Real.pi_pos
      field_simp
    rw [loop,hs]
    exact hu j
  obtain ⟨m,hm⟩ := h _ hh
  refine ⟨m,?_⟩
  rw [div_sub' hq.ne'] at hm
  rw [abs_div,abs_of_pos hq,div_lt_div_iff_of_pos_right hq] at hm
  rw [mul_left_comm _ (a:ℂ),re_ofReal_mul]
  exact hm

end Ngon.Six.Frequencies
