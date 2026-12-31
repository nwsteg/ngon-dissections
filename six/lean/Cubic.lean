import Along
import Diagonal

/-!
Eliminate the second and third moments. The only input to the main identity
is a polynomial relation on a subspace. No division by a rational function
is needed on a hyperplane on which it might have a pole.
-/
noncomputable section
namespace Ngon.Six
open Module Finset LinearMap Diagonal

variable {K I : Type*} [Field K] [Fintype I]

namespace Along

omit [Fintype I] in
theorem coord (i : I) : Along (fun x : I → K => x i) := linear (LinearMap.proj i : (I → K) →ₗ[K] K)

theorem diagonal (c : I → K) (n : ℕ) : Along (power c n) := by
  unfold power
  exact Along.sum univ (F := fun i (x : I → K) => c i * x i ^ n)
    (fun i => (const (c i)).mul ((coord i).pow n))

end Along

namespace Cutting

def tensor {E : Type*} [AddCommGroup E] [Module K E]
    (A B : E →ₗ[K] K) : LinearMap.BilinForm K E :=
  LinearMap.mk₂ K (fun x y => A x * B y)
    (by intro x y z; simp [add_mul])
    (by intro a x y; simp [mul_assoc])
    (by intro x y z; simp [mul_add])
    (by intro a x y; simp only [map_smul, smul_eq_mul]; ring)

@[simp] theorem tensor_apply {E : Type*} [AddCommGroup E] [Module K E]
    (A B : E →ₗ[K] K) (x y : E) : tensor A B x y = A x * B y := rfl

end Cutting

namespace Cubic

theorem diag_sq (c x : I → K) : form c x x = power c 2 x := by
  simp only [form_apply, power, sq, mul_assoc]

theorem diag_sub (b d x : I → K) (n : ℕ) :
    power (b - d) n x = power b n x - power d n x := by
  simp [power, sub_mul, sum_sub_distrib]

variable [CharZero K] {U : Submodule K (I → K)} {c b d : I → K}

theorem misses (hc : ∀ i, c i ≠ 0)
    (hd : Fintype.card I + 1 ≤ 2 * finrank K U) :
    ∃ x ∈ U, power c 2 x ≠ 0 := by
  by_contra! h
  have := half hc h
  omega

theorem misses_slice (A : (I → K) →ₗ[K] K)
    (hc : ∀ i, c i ≠ 0) (hd : Fintype.card I + 3 ≤ 2 * finrank K U) :
    ∃ x ∈ U ⊓ A.ker, power c 2 x ≠ 0 := by
  apply misses hc
  have := Cutting.dim A U
  omega

/-- The cleared polynomial identity of the third-order cancellation. -/
def Identity (U : Submodule K (I → K)) (A D C : (I → K) →ₗ[K] K) (b d c : I → K) :=
  ∀ x ∈ U, 2 * (A x - D x) * (power c 3 x - 3 * power d 2 x * C x) =
    3 * (power b 2 x - power d 2 x) * (power c 2 x - 2 * D x * C x)

/-- A regular second-order elimination gives two linear forms. The first
hypothesis says that the second-order diagonal difference never degenerates. -/
theorem split [Infinite K] {A D C : (I → K) →ₗ[K] K}
    (hbd : ∀ i, (b - d) i ≠ 0)
    (hd : Fintype.card I + 3 ≤ 2 * finrank K U)
    (hne : ∃ x ∈ U, A x - D x ≠ 0) (h : Identity U A D C b d c) :
    ∃ X Y : (I → K) →ₗ[K] K, X + Y = C ∧
      (∀ x ∈ U, power c 2 x = 2 * A x * X x + 2 * D x * Y x) ∧
      (∀ x ∈ U, power c 3 x = 3 * power b 2 x * X x + 3 * power d 2 x * Y x) := by
  let R := form c - (2 : K) • Cutting.tensor D C
  have hr (x : I → K) : R x x = power c 2 x - 2 * D x * C x := by
    change form c x x - 2 * (D x * C x) = _
    rw [diag_sq, mul_assoc]
  have hker : ∀ x ∈ U ⊓ (A - D).ker, R x x = 0 := by
    apply Along.cancel_on _ (Along.diagonal (b - d) 2) (Along.quad R)
      (misses_slice _ hbd hd)
    intro x hx
    have h₀ := h x hx.1
    have he : A x - D x = 0 := hx.2
    rw [diag_sub, hr]
    rw [he] at h₀
    linear_combination -h₀ / 3
  obtain ⟨L, hL⟩ := Cutting.divide U R (A - D) hker
  let X : (I → K) →ₗ[K] K := (2 : K)⁻¹ • L
  let Y : (I → K) →ₗ[K] K := C - X
  have h₂ : ∀ x ∈ U, power c 2 x = 2 * A x * X x + 2 * D x * Y x := by
    intro x hx
    have hl := hL x hx
    rw [hr, LinearMap.sub_apply] at hl
    change power c 2 x = 2 * A x * ((2 : K)⁻¹ * L x) +
      2 * D x * (C x - (2 : K)⁻¹ * L x)
    linear_combination hl
  refine ⟨X, Y, by simp [Y], h₂, ?_⟩
  have hreg := (Along.diagonal c 3).sub
    ((((Along.const (3 : K)).mul (Along.diagonal b 2)).mul (Along.linear X)).add
     (((Along.const (3 : K)).mul (Along.diagonal d 2)).mul (Along.linear Y)))
  intro x hx
  apply sub_eq_zero.mp
  refine Along.cancel_on U ((Along.linear A).sub (Along.linear D)) hreg hne ?_ x hx
  intro y hy
  have hh := h y hy
  rw [h₂ y hy] at hh
  have hy' : Y y = C y - X y := rfl
  rw [hy'] at hh ⊢
  linear_combination hh / 2

omit [CharZero K] in
/-- The two cuts preserve half the ambient dimension and annihilate both forms. -/
theorem cuts {A D X Y : (I → K) →ₗ[K] K}
    (hd : Fintype.card I + 4 ≤ 2 * finrank K U)
    (h₂ : ∀ x ∈ U, power c 2 x = 2 * A x * X x + 2 * D x * Y x)
    (h₃ : ∀ x ∈ U, power c 3 x = 3 * power b 2 x * X x + 3 * power d 2 x * Y x) :
    let W := (U ⊓ X.ker) ⊓ Y.ker
    Fintype.card I ≤ 2 * finrank K W ∧
    (∀ x ∈ W, power c 2 x = 0) ∧ (∀ x ∈ W, power c 3 x = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have := Cutting.dim X U
    have := Cutting.dim Y (U ⊓ X.ker)
    omega
  · rintro x ⟨⟨hu,hx⟩,hy⟩
    simp [h₂ _ hu, mem_ker.mp hx, mem_ker.mp hy]
  · rintro x ⟨⟨hu,hx⟩,hy⟩
    simp [h₃ _ hu, mem_ker.mp hx, mem_ker.mp hy]

omit [CharZero K] in
theorem cubic_dif (c e h : I → K) :
    power c 3 (e + h) - power c 3 (e - h) - 2 * power c 3 h =
      6 * form c (e * e) h := by
  simp only [power, form_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
    mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [CharZero K] in
theorem quad_dif (b e h : I → K) :
    power b 2 (e + h) + power b 2 (e - h) - 2 * power b 2 h =
      2 * power b 2 e := by
  simp only [power, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Directional information at a vector on the two cutting hyperplanes.
The identity is a finite difference and needs no analytic derivative. -/
theorem derivative {X Y : (I → K) →ₗ[K] K}
    (h₃ : ∀ x ∈ U, power c 3 x = 3 * power b 2 x * X x + 3 * power d 2 x * Y x)
    {e h : I → K} (he : e ∈ U) (hh : h ∈ U) (hx : X e = 0) (hy : Y e = 0) :
    form c (e * e) h = power b 2 e * X h + power d 2 e * Y h := by
  have hc := cubic_dif c e h
  rw [h₃ _ (U.add_mem he hh), h₃ _ (U.sub_mem he hh), h₃ _ hh,
    map_add, map_add, map_sub, map_sub, hx, hy] at hc
  linear_combination (-hc + 3 * X h * (quad_dif b e h) + 3 * Y h * (quad_dif d e h)) / 6

section
variable [DecidableEq I]

def two (K : Type*) [Field K] (i j : I) : I → K := Pi.single i 1 + Pi.single j 1

omit [CharZero K] in
theorem value {i j : I} (h : j ≠ i) (b : I → K) : power b 2 (two K i j) = b i + b j := by
  rw [← diag_sq]
  simp only [two, map_add]
  simp [h, h.symm]

omit [CharZero K] [Fintype I] in
theorem sq_two {i j : I} (h : j ≠ i) : two K i j * two K i j = two K i j := by
  ext k
  by_cases h₁ : k = i
  · subst k
    simp [two, h.symm]
  by_cases h₂ : k = j
  · subst k
    simp [two, h]
  simp [two, h₁, h₂]

/-- From the third-order polynomial identity to explicit differences on all pairs. -/
theorem rigid [Infinite K] {A D C : (I → K) →ₗ[K] K}
    (hc : ∀ i, c i ≠ 0) (hbd : ∀ i, (b - d) i ≠ 0)
    (hd : Fintype.card I + 4 ≤ 2 * finrank K U)
    (hne : ∃ x ∈ U, A x - D x ≠ 0) (h : Identity U A D C b d c) :
    ∃ (X Y : (I → K) →ₗ[K] K) (F : I → I), Function.Involutive F ∧
      ∀ i, F i ≠ i ∧ c (F i) = -c i ∧ two K i (F i) ∈ U ∧
        ∀ z ∈ U, c i * (z i - z (F i)) =
          (b i + b (F i)) * X z + (d i + d (F i)) * Y z := by
  obtain ⟨X, Y, _, h₂, h₃⟩ := split hbd (by omega) hne h
  obtain ⟨dim, hw₂, hw₃⟩ := cuts hd h₂ h₃
  choose F hn heq hop hv using Diagonal.pair hc hw₂ hw₃ dim
  have inv : Function.Involutive F := by
    intro i
    exact (Diagonal.unique hc hw₂ hw₃ dim (F i)).unique
      ⟨hn (F i), heq (F i)⟩ ⟨(hn i).symm, fun x hx => (heq i x hx).symm⟩
  refine ⟨X, Y, F, inv, fun i => ⟨hn i, hop i, (hv i).1.1, ?_⟩⟩
  intro z hz
  have he := hv i
  have ht := derivative h₃ (e := two K i (F i)) he.1.1 hz he.1.2 he.2
  rw [value (hn i), value (hn i), sq_two (hn i), form_swap] at ht
  simp only [two, map_add, form_unit, hop i] at ht
  linear_combination ht
end
end Cubic
end Ngon.Six
