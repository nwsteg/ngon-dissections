import Weighted

/-!
A real exponential, chosen uniformly for all rows, detects one pair of
opposite angles. A maximum-norm estimate will rule out a nonzero kernel.
-/
noncomputable section
namespace Ngon.Six.Kernel
open Finset PairData

variable {G I : Type*} {K : Subfield ℂ} [CommGroup G] (R : Rot K G)

theorem large_expo {x : ℂ} {B : ℝ} (hb : 0 ≤ B) (hx : B < |x.re|) :
    expo x ≠ expo (-x) ∧ B < ‖expo x + expo (-x)‖ := by
  have hh : x.re ≠ 0 := abs_pos.mp (hb.trans_lt hx)
  unfold expo
  rw [Complex.neg_re]
  constructor
  · intro he
    have heq := Real.exp_injective (Complex.ofReal_injective he)
    exact hh (by linarith)
  rw [← Complex.ofReal_add, Complex.norm_of_nonneg
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  rcases lt_abs.mp hx with h|h
  · linarith [Real.add_one_le_exp x.re, Real.exp_pos (-x.re)]
  · linarith [Real.add_one_le_exp (-x.re), Real.exp_pos x.re]

theorem amplifier [Fintype G] (B : ℝ) (hB : 0 ≤ B) :
    ∃ a : ℂ, ∀ z : G, expo (R.val z * a) ≠ expo (-(R.val z * a)) ∧
      B < ‖expo (R.val z * a) + expo (-(R.val z * a))‖ := by
  classical
  obtain ⟨t,ht⟩ := Finset.exists_notMem
    (univ.image fun z : G => (R.val z).re / (R.val z).im)
  let u : ℂ := ⟨1,t⟩
  have h (z : G) : 0 < |(R.val z * u).re| := by
    apply abs_pos.mpr
    rw [Complex.mul_re]
    change (R.val z).re * 1 - (R.val z).im * t ≠ 0
    intro he
    rw [mul_one, sub_eq_zero] at he
    by_cases hz : (R.val z).im = 0
    · exact R.ne z (Complex.ext (by simpa [hz] using he) hz)
    apply ht
    exact mem_image.mpr ⟨z, mem_univ _, (div_eq_iff hz).mpr (by rw [mul_comm t]; exact he)⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun z => |(R.val z * u).re|) univ_nonempty
  let scale := (B + 1) / |(R.val i * u).re|
  have hsc : 0 < scale := div_pos (by linarith) (h i)
  refine ⟨u * scale, fun z => large_expo hB ?_⟩
  rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, abs_mul, abs_of_pos hsc]
  have h₀ : |(R.val i * u).re| * scale = B+1 := by
    dsimp only [scale]
    rw [mul_comm, div_mul_cancel₀ _ (h i).ne']
  exact lt_of_lt_of_le (by linarith : B < |(R.val i * u).re| * scale)
    (mul_le_mul_of_nonneg_right (hi z (mem_univ _)) hsc.le)

/-- Paired geometry, after undoing the character. -/
structure Sides (A : I → G) (e : I → ℂ) (F : I → I) (i : I) (t : G) (s : ℂ) : Prop where
  invol : Function.Involutive F
  free : ∀ j, F j ≠ j
  sign : ∀ j, ‖e j‖ = 1
  neg : R.val t = -1
  inv : t⁻¹ = t
  start : A (F i) = A i * t ∧ e (F i) = e i * s
  move : ∀ j, (A (F j) = A j ∧ e (F j) = -e j) ∨
    (A (F j) = A j * t ∧ e (F j) = e j * s)

variable {R} {A : I → G} {e b : I → ℂ} {F : I → I} {i : I} {t : G} {s : ℂ}

theorem Sides.reverse (h : Sides R A e F i t s) :
    Sides R (fun j => (A j)⁻¹) e F i t s := by
  refine ⟨h.invol, h.free, h.sign, h.neg, h.inv, ?_, ?_⟩
  · exact ⟨by rw [h.start.1, mul_inv, h.inv], h.start.2⟩
  intro j
  rcases h.move j with ⟨hA,he⟩|⟨hA,he⟩
  · exact Or.inl ⟨congrArg Inv.inv hA,he⟩
  · exact Or.inr ⟨by rw [hA, mul_inv, h.inv],he⟩

theorem sides {v : ℂ} {d : ℕ} (he : ∀ j, e j = 1 ∨ e j = -1)
    (h : Paired (fun j => R.val (A j)) (twist R A e d) b F v) :
    ∃ i t s, Sides R A e F i t s := by
  obtain ⟨i,hi⟩ := h.opposite
  let t := (A i)⁻¹ * A (F i)
  let s := (-1 : ℂ) ^ d
  have hneg : R.val t = -1 := by
    dsimp only [t]
    rw [map_mul, R.inv, hi, mul_neg, inv_mul_cancel₀ (R.ne _)]
  have hinv : t⁻¹ = t := by
    apply R.inj
    rw [R.inv, hneg, inv_neg, inv_one]
  have flip (j : I) (hj : R.val (A (F j)) = -R.val (A j)) :
      A (F j) = A j * t ∧ e (F j) = e j * s := by
    refine ⟨R.inj (by rw [hj, map_mul, hneg, mul_neg, mul_one]), ?_⟩
    have hh := (h.angle j).resolve_left (by
      rintro ⟨h₀,_⟩
      have heq := hj.symm.trans h₀
      exact R.ne _ (by linear_combination -heq / 2))
    have hw := hh.2
    unfold twist at hw
    rw [hj, neg_eq_neg_one_mul, mul_pow] at hw
    apply mul_right_cancel₀ (pow_ne_zero d (R.ne (A j)))
    calc
      _ = e (F j) * (s * R.val (A j) ^ d) * s := by
        have hsq : s * s = 1 := by
          dsimp only [s]
          rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
        rw [mul_assoc, mul_comm s, mul_assoc, hsq, mul_one]
      _ = _ := by rw [show e (F j) * (s * R.val (A j) ^ d) = _ from hw]; ring
  refine ⟨i,t,s,h.invol,h.free,?_,hneg,hinv,flip i hi,?_⟩
  · intro j
    rcases he j with h|h <;> simp [h]
  intro j
  rcases h.angle j with ⟨h₀,h₁⟩|⟨h₀,_⟩
  · refine Or.inl ⟨R.inj h₀, ?_⟩
    unfold twist at h₁
    rw [h₀, ← neg_mul] at h₁
    exact mul_right_cancel₀ (pow_ne_zero d (R.ne _)) h₁
  · exact Or.inr (flip j h₀)

end Ngon.Six.Kernel
