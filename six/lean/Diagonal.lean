import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Simultaneous zeros of a diagonal quadratic and cubic

Let W be a subspace of functions on a finite set over a field of characteristic
zero. Suppose the quadratic and cubic with the same nonzero diagonal
coefficients vanish on W. If W has at least half the ambient dimension, its
coordinates must occur in pairs with opposite coefficients. This is the
linear algebra step of the rank argument in rank.md.
-/

noncomputable section
namespace Ngon.Six.Diagonal

open Module LinearMap Finset

variable {K I : Type*} [Field K] [Fintype I]

def form (c : I → K) : LinearMap.BilinForm K (I → K) :=
  LinearMap.mk₂ K (fun x y => ∑ i, c i * x i * y i)
    (by
      intro x y z
      simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib])
    (by
      intro a x y
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      ring)
    (by
      intro x y z
      simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (by
      intro a x y
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      ring)

theorem form_apply (c x y : I → K) :
    form c x y = ∑ i, c i * x i * y i := rfl

theorem form_swap (c x y : I → K) : form c x y = form c y x := by
  simp only [form_apply]
  apply sum_congr rfl
  intro i _
  ring

@[simp] theorem form_unit [DecidableEq I] (c x : I → K) (i : I) (a : K) :
    form c x (Pi.single i a) = c i * x i * a := by
  simp [form_apply, Pi.single_apply, mul_ite]

theorem good {c : I → K} (hc : ∀ i, c i ≠ 0) : (form c).Nondegenerate := by
  classical
  constructor
  · intro x h
    funext i
    simpa [hc i] using h (Pi.single i 1)
  · intro x h
    funext i
    simpa [form_swap c (Pi.single i 1), hc i] using h (Pi.single i 1)

def power (c : I → K) (n : ℕ) (x : I → K) := ∑ i, c i * x i ^ n

theorem polar₂ (c x y : I → K) :
    2 * form c x y = power c 2 (x + y) - power c 2 x - power c 2 y := by
  simp only [form_apply, power, Pi.add_apply, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem polar₃ (c x y z : I → K) :
    6 * form c z (x * y) =
      power c 3 (x + y + z) - power c 3 (x + y) - power c 3 (x + z) -
      power c 3 (y + z) + power c 3 x + power c 3 y + power c 3 z := by
  simp only [form_apply, power, Pi.add_apply, Pi.mul_apply, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable [CharZero K] {c : I → K} {W : Submodule K (I → K)}

theorem isotropic (h₂ : ∀ x ∈ W, power c 2 x = 0) :
    W ≤ (form c).orthogonal W := by
  intro x hx
  rw [BilinForm.mem_orthogonal_iff]
  intro y hy
  have h := polar₂ c y x
  rw [h₂ _ hx, h₂ _ hy, h₂ _ (W.add_mem hy hx)] at h
  exact (mul_eq_zero.mp (by simpa only [sub_zero] using h :
    (2 : K) * form c y x = 0)).resolve_left (by norm_num)

theorem half (hc : ∀ i, c i ≠ 0) (h₂ : ∀ x ∈ W, power c 2 x = 0) :
    2 * finrank K W ≤ Fintype.card I := by
  have h := Submodule.finrank_mono (isotropic h₂)
  rw [BilinForm.finrank_orthogonal (good hc), finrank_pi] at h
  omega

theorem self (hc : ∀ i, c i ≠ 0) (h₂ : ∀ x ∈ W, power c 2 x = 0)
    (hd : Fintype.card I ≤ 2 * finrank K W) : W = (form c).orthogonal W := by
  apply Submodule.eq_of_le_of_finrank_le (isotropic h₂)
  rw [BilinForm.finrank_orthogonal (good hc), finrank_pi]
  omega

theorem product (hs : W = (form c).orthogonal W)
    (h₃ : ∀ x ∈ W, power c 3 x = 0)
    {x y : I → K} (hx : x ∈ W) (hy : y ∈ W) : x * y ∈ W := by
  rw [hs, BilinForm.mem_orthogonal_iff]
  intro z hz
  have h := polar₃ c x y z
  rw [h₃ _ hx, h₃ _ hy, h₃ _ hz, h₃ _ (W.add_mem hx hy), h₃ _ (W.add_mem hx hz),
      h₃ _ (W.add_mem hy hz), h₃ _ (W.add_mem (W.add_mem hx hy) hz)] at h
  exact (mul_eq_zero.mp (by simpa only [sub_zero, add_zero] using h :
    (6 : K) * form c z (x * y) = 0)).resolve_left (by norm_num)

omit [CharZero K] in
theorem all_active (hs : W = (form c).orthogonal W) (i : I) :
    ∃ x ∈ W, x i ≠ 0 := by
  classical
  by_contra! h
  have hm : (Pi.single i (1 : K) : I → K) ∈ W := by
    rw [hs, BilinForm.mem_orthogonal_iff]
    intro x hx
    simp [h x hx]
  simpa using h _ hm

theorem exists_mate (hc : ∀ i, c i ≠ 0)
    (h₂ : ∀ x ∈ W, power c 2 x = 0) (h₃ : ∀ x ∈ W, power c 3 x = 0)
    (hd : Fintype.card I ≤ 2 * finrank K W) (i : I) :
    ∃ j : I, j ≠ i ∧ ∀ x ∈ W, x i = x j := by
  classical
  have hs := self hc h₂ hd
  let nz (x : I → K) := univ.filter fun j => x j ≠ 0
  have hex : ∃ n : ℕ, ∃ x ∈ W, x i ≠ 0 ∧ (nz x).card = n := by
    obtain ⟨x, hx, hi⟩ := all_active hs i
    exact ⟨_, x, hx, hi, rfl⟩
  obtain ⟨x, hx, hi, hmin⟩ := Nat.find_spec hex
  have hmore : ∃ j : I, j ≠ i ∧ x j ≠ 0 := by
    by_contra! h
    have h0 := h₂ _ hx
    unfold power at h0
    rw [sum_eq_single i (fun j _ hj => by simp [h j hj]) (by simp)] at h0
    exact (mul_ne_zero (hc i) (pow_ne_zero 2 hi)) h0
  obtain ⟨j, hj, hnj⟩ := hmore
  refine ⟨j, hj, ?_⟩
  intro y hy
  by_contra hn
  let z : I → K := x * y - y j • x
  have hz : z ∈ W := W.sub_mem (product hs h₃ hx hy) (W.smul_mem _ hx)
  have hzi : z i ≠ 0 := by
    simpa only [z, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (y j), ← mul_sub] using mul_ne_zero hi (sub_ne_zero.mpr hn)
  have hsupp : nz z ⊆ nz x := by
    intro k hk
    simp only [nz, mem_filter, mem_univ, true_and] at hk ⊢
    intro h
    exact hk (by simp [z, h])
  have hsub : nz z ⊂ nz x := by
    rw [ssubset_iff_of_subset hsupp]
    exact ⟨j, by simp [nz, hnj], by simp [nz, z, mul_comm]⟩
  have hlt := card_lt_card hsub
  rw [hmin] at hlt
  exact Nat.not_le.mpr hlt (Nat.find_min' hex ⟨z, hz, hzi, rfl⟩)

section
variable [DecidableEq I]

/-- The mate has opposite coefficient, and its two-entry indicator belongs to W. -/
theorem pair (hc : ∀ i, c i ≠ 0) (h₂ : ∀ x ∈ W, power c 2 x = 0)
    (h₃ : ∀ x ∈ W, power c 3 x = 0) (hd : Fintype.card I ≤ 2 * finrank K W)
    (i : I) :
    ∃ j : I, j ≠ i ∧ (∀ x ∈ W, x i = x j) ∧ c j = -c i ∧
      (Pi.single i 1 + Pi.single j 1 : I → K) ∈ W := by
  obtain ⟨j, hj, he⟩ := exists_mate hc h₂ h₃ hd i
  have hs := self hc h₂ hd
  let v : I → K := Pi.single i (c j) - Pi.single j (c i)
  have hv : v ∈ W := by
    rw [hs, BilinForm.mem_orthogonal_iff]
    intro y hy
    simp only [v, map_sub, form_unit, he y hy]
    ring
  have hop : c j = -c i := by
    simpa [v, Pi.single_apply, hj, Ne.symm hj] using he _ hv
  refine ⟨j, hj, he, hop, ?_⟩
  rw [hs, BilinForm.mem_orthogonal_iff]
  intro y hy
  simp only [map_add, form_unit, he y hy, hop]
  ring

theorem unique (hc : ∀ i, c i ≠ 0) (h₂ : ∀ x ∈ W, power c 2 x = 0)
    (h₃ : ∀ x ∈ W, power c 3 x = 0) (hd : Fintype.card I ≤ 2 * finrank K W)
    (i : I) : ∃! j : I, j ≠ i ∧ ∀ x ∈ W, x i = x j := by
  obtain ⟨j, hj, he, _, hv⟩ := pair hc h₂ h₃ hd i
  refine ⟨j, ⟨hj, he⟩, ?_⟩
  rintro k ⟨hk, heq⟩
  by_contra hn
  simpa [Pi.single_apply, hk, hn, Ne.symm hj] using heq _ hv
end

end Ngon.Six.Diagonal
