import RegThree.Endpoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Finite view matrices

This extends the use of adjacent minors in RegThree.Mass and
RegThree.Endpoint to an arbitrary finite family of placements.
The dual determinant gives finite, integral left null vectors.
-/

noncomputable section
namespace Ngon.Six.Views
open RegThree Finset Module

variable {Y I : Type*} [Fintype I]

structure Moves (Y I : Type*) where
  step : I → Equiv.Perm Y
  shift : I → Y → ℂ

variable (M : Moves Y I)

def op : (Y → Mass) →ₗ[Mass] (Y → Mass) where
  toFun F y := ∑ i, X (M.shift i y) * F (M.step i y)
  map_add' := by
    intro F G
    funext y
    simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro a F
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem apply_op (F : Y → Mass) (y : Y) :
    op M F y = ∑ i, X (M.shift i y) * F (M.step i y) := rfl

def Solves (r : ℂ) (A B : Y → Mass) :=
  ∃ F : ℕ → Y → Mass, ∀ j, op M (F j) = edge r j • A + opp r j • B

variable {M} {r : ℂ} {A B : Y → Mass}

theorem Solves.minors (h : Solves M r A B) :
    ∃ N : ℕ → Y → Mass, ∀ j, op M (N j) = minor r j • A := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun j => opp r (j+1) • F j - opp r j • F (j+1), fun j => ?_⟩
  rw [map_sub, map_smul, map_smul, hF, hF]
  funext y
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, minor]
  ring

variable [Fintype Y]

theorem sum_op (F : Y → Mass) :
    ∑ y, weight (op M F y) = Fintype.card I * ∑ y, weight (F y) := by
  simp only [apply_op, map_sum, map_mul, weight_X, one_mul]
  rw [sum_comm]
  have e (i : I) : ∑ y, weight (F (M.step i y)) = ∑ y, weight (F y) :=
    Equiv.sum_comp (M.step i) (fun y => weight (F y))
  simp only [e, sum_const, card_univ, nsmul_eq_mul]

/-- An indivisible right side forces singularity over the mass ring. -/
theorem singular (h : Solves M r A B) (hc : minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0))
    (ha : ¬ (Fintype.card I : ℤ) ∣ ∑ y, weight (A y)) :
    LinearMap.det (op M) = 0 := by
  obtain ⟨N,hN⟩ := h.minors
  by_contra hn
  have hi : Function.Injective (op M) :=
    LinearMap.ker_eq_bot.mp (by
      by_contra hk
      exact hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk))
  have hm (j : ℕ) : minor r 0 • N j = minor r j • N 0 := by
    apply hi
    rw [map_smul, map_smul, hN, hN, smul_comm]
  have hd (y : Y) : minor r 0 ∣ N 0 y :=
    hc.2 _ fun j => ⟨N j y, (congrFun (hm j) y).symm⟩
  choose W hW using hd
  have he : op M W = A := by
    have heq : N 0 = minor r 0 • W := funext hW
    have hh := hN 0
    rw [heq, map_smul] at hh
    exact funext fun y => mul_left_cancel₀ hc.1 (congrFun hh y)
  apply ha
  rw [← he, sum_op]
  exact dvd_mul_right _ _

def Null (M : Moves Y I) (u : Y → Mass) :=
  ∀ F, ∑ y, op M F y * u y = 0

theorem null_of_singular (h : LinearMap.det (op M) = 0) :
    ∃ u, u ≠ 0 ∧ Null M u := by
  classical
  have hdual : LinearMap.det (op M).dualMap = 0 := by
    rw [LinearMap.det_dualMap, h]
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdual)
  let u := fun y => f (Pi.single y 1)
  have he (F : Y → Mass) : f F = ∑ y, F y * u y := by
    calc
      _ = f (∑ y, Pi.single y (F y)) := by rw [univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [show (Pi.single y (F y) : Y → Mass) = F y • Pi.single y (1 : Mass) by
          rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
        rfl
  refine ⟨u, fun hu => hne ?_, fun F => ?_⟩
  · apply LinearMap.ext
    intro F
    simp [he, hu]
  · rw [← he]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hf) F

variable {u : Y → Mass}

theorem Null.column (h : Null M u) (y : Y) :
    ∑ i, X (M.shift i ((M.step i).symm y)) * u ((M.step i).symm y) = 0 := by
  classical
  have hh := h (Pi.single y 1)
  simp only [apply_op, sum_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, ← Equiv.eq_symm_apply] at hh
  rw [sum_comm] at hh
  simpa using hh


open AddMonoidAlgebra

/-- Translate the target columns by a symmetry that commutes with the
placement action on views and transforms all shifts by an additive map. -/
theorem Null.rotated (h : Null M u) (he : Solves M r A B)
    (hc : minor r 0 ≠ 0) (ha : ∀ y, A y = 0 ∨ A y = 1)
    (σ : Equiv.Perm Y) (D : ℂ →+ ℂ) (hd : Function.Injective D)
    (hs : ∀ i y, M.step i (σ y) = σ (M.step i y))
    (ht : ∀ i y, M.shift i (σ y) = D (M.shift i y)) :
    ∑ y, A y * u (σ y) = 0 := by
  obtain ⟨N,hN⟩ := he.minors
  let T := mapDomainRingHom ℤ D
  have hi : Function.Injective T := mapDomain_injective hd
  have hn : T (minor r 0) ≠ 0 := fun hn => hc (hi (hn.trans (map_zero T).symm))
  have hx (z : ℂ) : T (X z) = X (D z) := mapDomain_single
  have ho (y : Y) : T (A y) = A y := by
    rcases ha y with hy|hy <;> simp [hy]
  let F := fun y => T (N 0 (σ.symm y))
  have hom (y : Y) : op M F (σ y) = T (minor r 0) * A y := by
    calc
      _ = T (op M (N 0) y) := by
        simp only [apply_op, map_sum, map_mul, F, hs, ht, Equiv.symm_apply_apply, hx]
      _ = _ := by rw [hN, Pi.smul_apply, smul_eq_mul, map_mul, ho]
  apply mul_left_cancel₀ hn
  rw [mul_zero, mul_sum, ← h F, ← Equiv.sum_comp σ (fun y => op M F y * u y)]
  exact sum_congr rfl fun y _ => by rw [hom, mul_assoc]

end Ngon.Six.Views
