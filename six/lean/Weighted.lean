import Mathlib.Analysis.SpecialFunctions.Exp
import FreePairs

/-!
# Specialization of a common kernel

A plain substitution might annihilate every entry of a group-ring vector.
Instead weight the endpoint masses first, and take the first surviving
moment of the weighted array. It is a nonzero common kernel after the
prescribed substitution.
-/
noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module Finset Mass PairData

variable {K : Subfield ℂ} {I J G : Type*} [CommGroup G]
  [Fintype I] [Fintype J] {R : Rot K G} {A : I → G} {b e : I → ℂ}
  {p : J → ℂ} {w : G → J → ℂ}

/-- A change of prototype origin gives the same equations after translating
the test at each column. -/
theorem Kills.recentered (h : Kills R A e b p w) (v : ℂ) :
    Kills R A e (recenter R A b v) p w := by
  intro x f
  rw [← h x (fun t => f (t - R.val x * v))]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  have h₀ : R.val (x * (A i)⁻¹) * R.val (A i) = R.val x := by
    rw [← map_mul, inv_mul_cancel_right]
  rw [recenter, mul_sub, ← mul_assoc, h₀, add_sub_assoc]

def expo (x : ℂ) : ℂ := ↑(Real.exp x.re)

@[simp] theorem expo_zero : expo 0 = 1 := by simp [expo]

theorem expo_ne (x : ℂ) : expo x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem expo_add (x y : ℂ) : expo (x + y) = expo x * expo y := by
  simp only [expo, Complex.add_re, Real.exp_add, Complex.ofReal_mul]

/-- The specialized column equations. -/
def Null (R : Rot K G) (A : I → G) (e b : I → ℂ) (y : G → ℂ) :=
  ∀ x : G, ∑ i, e i *
    (expo (R.val (x * (A i)⁻¹) * b i) * y (x * (A i)⁻¹)) = 0

def weighted (f : ℂ →ₗ[K] ℂ) (p : J → ℂ) (w : G → J → ℂ) (z : G) (j : J) :=
  w z j * expo (f (p j))

def result (f : ℂ →ₗ[K] ℂ) (p : J → ℂ) (w : G → J → ℂ) (m : ℕ) (z : G) :=
  Mass.moment (weighted f p w z) p m

def Least (f : ℂ →ₗ[K] ℂ) (p : J → ℂ) (w : G → J → ℂ) (m : ℕ) :=
  ∀ n < m, ∀ z, result f p w n z = 0

omit [CommGroup G] in
theorem exists_least (f : ℂ →ₗ[K] ℂ) (hp : Function.Injective p)
    (hw : ∃ z j, w z j ≠ 0) : ∃ m, Least f p w m ∧ ∃ z, result f p w m z ≠ 0 := by
  classical
  have hex : ∃ m z, result f p w m z ≠ 0 := by
    obtain ⟨z,j,h⟩ := hw
    have hn : weighted f p w z j ≠ 0 := mul_ne_zero h (expo_ne _)
    obtain ⟨m,hm⟩ := Mass.moment_ne hp hn
    exact ⟨m,z,hm⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro n hn z
  by_contra h
  exact Nat.not_le.mpr hn (Nat.find_min' hex ⟨z,h⟩)

omit [CommGroup G] in
theorem shifted_result {f : ℂ →ₗ[K] ℂ} {m : ℕ} (h : Least f p w m)
    (z : G) (a : ℂ) :
    (∑ j, w z j * (expo (f (p j + a)) * mono m (p j + a))) =
      expo (f a) * result f p w m z := by
  have hx := Mass.shift (weighted f p w z) p m 0 a (fun n hn => h n hn z)
  simp only [Nat.add_zero, Nat.zero_add, range_one, sum_singleton, mono_zero, Nat.sub_zero, one_mul] at hx
  unfold result
  rw [← hx, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_add, expo_add]
  unfold weighted
  ring

theorem Kills.specialize (h : Kills R A e b p w)
    {f : ℂ →ₗ[K] ℂ} {m : ℕ} (hm : Least f p w m) :
    Null R A e (fun i => f (b i)) (result f p w m) := by
  intro x
  have hx := h x (fun a => expo (f a) * mono m a)
  simp only [shifted_result hm, R.map] at hx
  exact hx

theorem both (h : Kills R A e b p w)
    (h' : Kills R (fun i => (A i)⁻¹) e (fun i => conj (b i)) p w)
    (hp : Function.Injective p) (hw : ∃ z j, w z j ≠ 0)
    (v : ℂ) (f : ℂ →ₗ[K] ℂ) :
    ∃ y, (∃ z, y z ≠ 0) ∧ Null R A e (fun i => f (recenter R A b v i)) y ∧
      Null R (fun i => (A i)⁻¹) e (fun i => f (conj (recenter R A b v i))) y := by
  obtain ⟨m,hm,hz⟩ := exists_least f hp hw
  refine ⟨_, hz, (h.recentered v).specialize hm, ?_⟩
  have hrec := (h'.recentered (conj v)).specialize hm
  simpa only [recenter, map_sub, map_mul, R.star] using hrec

end Ngon.Six.Kernel
