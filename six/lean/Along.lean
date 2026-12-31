import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Elementary polynomial identities on an arbitrary vector space.
Restriction to affine lines suffices, even if the space of substitutions
is infinite dimensional. In particular cancellation on one hyperplane is
justified without dividing by an expression at one of its zeros.
-/

noncomputable section
namespace Ngon.Six

open Polynomial Module

variable {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]

def Along (f : E → K) := ∀ x y : E, ∃ p : K[X], ∀ t : K, p.eval t = f (x + t • y)

namespace Along

variable {f g : E → K}

theorem const (c : K) : Along (fun _ : E => c) := by
  exact fun _ _ => ⟨C c, by simp⟩

theorem linear (A : E →ₗ[K] K) : Along (fun x => A x) := by
  intro x y
  refine ⟨C (A x) + X * C (A y), ?_⟩
  intro t
  simp
  exact mul_comm _ _

theorem add (hf : Along f) (hg : Along g) : Along (fun x => f x + g x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p + q, by simp [hp, hq]⟩

theorem sub (hf : Along f) (hg : Along g) : Along (fun x => f x - g x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p - q, by simp [hp, hq]⟩

theorem mul (hf : Along f) (hg : Along g) : Along (fun x => f x * g x) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p * q, by simp [hp, hq]⟩

theorem pow (hf : Along f) (n : ℕ) : Along (fun x => f x ^ n) := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  exact ⟨p ^ n, by simp [hp]⟩

theorem sum (s : Finset I) {F : I → E → K} (h : ∀ i, Along (F i)) :
    Along (fun x => ∑ i ∈ s, F i x) := by
  intro x y
  choose p hp using fun i => h i x y
  exact ⟨∑ i ∈ s, p i, by simp [eval_finsetSum, hp]⟩

theorem pre {E' : Type*} [AddCommGroup E'] [Module K E']
    (hf : Along f) (A : E' →ₗ[K] E) : Along (fun x => f (A x)) := by
  intro x y
  simpa using hf (A x) (A y)

theorem quad (B : LinearMap.BilinForm K E) : Along (fun x => B x x) := by
  intro x y
  refine ⟨C (B x x) + X * C (B x y) + X * C (B y x) + X ^ 2 * C (B y y), ?_⟩
  intro t
  simp
  ring

theorem cancel_on [Infinite K] (U : Submodule K E)
    (hf : Along f) (hg : Along g) (hne : ∃ x ∈ U, f x ≠ 0)
    (h : ∀ x ∈ U, f x * g x = 0) : ∀ x ∈ U, g x = 0 := by
  obtain ⟨p, hp, hfp⟩ := hne
  intro x hx
  obtain ⟨r, hr⟩ := hf p (x - p)
  obtain ⟨s, hs⟩ := hg p (x - p)
  have hprod : r * s = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul, eval_zero, hr, hs]
    exact h _ (U.add_mem hp (U.smul_mem t (U.sub_mem hx hp)))
  have hr0 : r ≠ 0 := by
    intro hr'
    apply hfp
    simpa [hr'] using (hr 0).symm
  have hs0 := (mul_eq_zero.mp hprod).resolve_left hr0
  simpa [hs0] using (hs 1).symm

theorem cancel [Infinite K] (hf : Along f) (hg : Along g) (hne : ∃ x, f x ≠ 0)
    (h : ∀ x, f x * g x = 0) : ∀ x, g x = 0 := by
  obtain ⟨p, hp⟩ := hne
  exact fun x => cancel_on ⊤ hf hg ⟨p, trivial, hp⟩ (fun y _ => h y) x trivial

end Along

open LinearMap

namespace Cutting

/-- A single scalar linear equation loses at most one dimension. -/
theorem dim [FiniteDimensional K E] (A : E →ₗ[K] K) (U : Submodule K E) :
    finrank K U ≤ finrank K ↥(U ⊓ A.ker) + 1 := by
  have h₁ := A.finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq U A.ker
  have h₃ := Submodule.finrank_le (U ⊔ A.ker)
  have h₄ := Submodule.finrank_le A.range
  rw [finrank_self] at h₄
  omega

/-- A quadratic vanishing on one slice factors there as a product of linear forms.
No nondegeneracy or symmetry of B is needed. -/
theorem divide (U : Submodule K E) (B : LinearMap.BilinForm K E) (A : E →ₗ[K] K)
    (h : ∀ x ∈ U ⊓ A.ker, B x x = 0) : ∃ L : E →ₗ[K] K, ∀ x ∈ U, B x x = A x * L x := by
  by_cases h₀ : ∀ x ∈ U, A x = 0
  · exact ⟨0, fun x hx => by simpa using h x ⟨hx, h₀ x hx⟩⟩
  push Not at h₀
  obtain ⟨x, hx, hn⟩ := h₀
  let p := (A x)⁻¹ • x
  have hp : p ∈ U := U.smul_mem _ hx
  have ha : A p = 1 := by simp [p, hn]
  refine ⟨B p + B.flip p - B p p • A, ?_⟩
  intro y hy
  have hq := h (y - A y • p)
    ⟨U.sub_mem hy (U.smul_mem _ hp), LinearMap.mem_ker.mpr (by simp [ha])⟩
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hq
  change B y y = A y * (B p y + B y p - B p p * A y)
  linear_combination hq

end Cutting

end Ngon.Six
