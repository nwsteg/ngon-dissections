import FiniteMass

/-!
# Translating the two finite sets of endpoint equations into moments

The group G indexes distinct rotations. Equations of the group ring are
written as equality after any complex-valued test of the positions. We
retain the angular index separately, making the common left kernel a
single finite list of coefficients for each row.
-/
noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module Finset Mass PairData

variable {K : Subfield ℂ} {G I J : Type*} [CommGroup G]

structure Rot (K : Subfield ℂ) (G : Type*) [CommGroup G] where
  val : G →* ℂ
  inj : Function.Injective val
  norm : ∀ z, ‖val z‖ = 1
  mem : ∀ z, val z ∈ K
  closed : ∀ x ∈ K, conj x ∈ K

variable (R : Rot K G)

theorem Rot.ne (x : G) : R.val x ≠ 0 := by
  intro hx
  have h := R.norm x
  rw [hx, norm_zero] at h
  exact zero_ne_one h

theorem Rot.inv (x : G) : R.val x⁻¹ = (R.val x)⁻¹ := by
  apply (mul_left_cancel₀ (R.ne x))
  rw [← map_mul, mul_inv_cancel, map_one, mul_inv_cancel₀ (R.ne x)]

theorem Rot.star (x : G) : conj (R.val x) = R.val x⁻¹ := by
  rw [R.inv, Complex.inv_eq_conj (R.norm x)]

theorem Rot.map (f : ℂ →ₗ[K] ℂ) (x : G) (y : ℂ) :
    f (R.val x * y) = R.val x * f y := by
  simpa only [Subfield.smul_def, smul_eq_mul] using f.map_smul ⟨R.val x, R.mem x⟩ y

def wave (d k : ℕ) (x : G) := R.val x ^ d * (R.val x)⁻¹ ^ k

theorem wave_mul (d k : ℕ) (x y : G) :
    wave R d k (x * y) = wave R d k x * wave R d k y := by
  simp only [wave, map_mul, mul_pow, mul_inv_rev]
  ring

theorem wave_sub (d k i : ℕ) (hi : i ≤ k) (x : G) :
    wave R d k x * R.val x ^ i = wave R d (k-i) x := by
  unfold wave
  rw [show (R.val x)⁻¹ ^ k = (R.val x)⁻¹ ^ (k-i) * (R.val x)⁻¹ ^ i from
      by rw [← pow_add, Nat.sub_add_cancel hi]]
  rw [mul_assoc, mul_assoc, ← mul_pow, inv_mul_cancel₀ (R.ne x), one_pow, mul_one]

def twist (A : I → G) (e : I → ℂ) (d : ℕ) (i : I) := e i * R.val (A i) ^ d

variable [Fintype I] [Fintype J]

/-- The column x equation against every point test. Each summand indexed by i
comes from row x times the inverse of the i-th angle. -/
def Kills (A : I → G) (e b : I → ℂ) (p : J → ℂ) (w : G → J → ℂ) :=
  ∀ (x : G) (f : ℂ → ℂ), ∑ i, e i * ∑ j, w (x * (A i)⁻¹) j *
      f (p j + R.val (x * (A i)⁻¹) * b i) = 0

def level (p : J → ℂ) (w : G → J → ℂ) (f : ℂ →ₗ[K] ℂ) (n : ℕ) (z : G) :=
  Mass.moment (w z) (fun j => f (p j)) n

def First (p : J → ℂ) (w : G → J → ℂ) (K : Subfield ℂ) (m : ℕ) :=
  ∀ f : ℂ →ₗ[K] ℂ, ∀ n < m, ∀ z, level p w f n z = 0

variable [Fintype G]

def characterSum (p : J → ℂ) (w : G → J → ℂ) (d m : ℕ)
    (f : ℂ →ₗ[K] ℂ) (k : ℕ) :=
  ∑ z, wave R d k z * level p w f (m+k) z

variable {R} {A : I → G} {e b : I → ℂ} {p : J → ℂ} {w : G → J → ℂ}

/-- Reindex columns by their contributing row. -/
theorem Kills.rows (h : Kills R A e b p w) (l : G → ℂ) (f : ℂ → ℂ) :
    ∑ i, ∑ z, e i * (l (z * A i) * ∑ j, w z j * f (p j + R.val z * b i)) = 0 := by
  calc
    _ = ∑ x, l x * ∑ i, e i * ∑ j, w (x * (A i)⁻¹) j *
          f (p j + R.val (x * (A i)⁻¹) * b i) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset I))]
      apply sum_congr rfl
      intro i _
      apply Fintype.sum_equiv (Equiv.mulRight (A i))
      intro z
      simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
      apply sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      apply sum_eq_zero
      intro x _
      rw [h x f, mul_zero]

omit [Fintype I] [Fintype G] in
theorem expanded {m : ℕ} (hm : First p w K m)
    (f : ℂ →ₗ[K] ℂ) (k : ℕ) (z : G) (i : I) (R : Rot K G) (b : I → ℂ) :
    (∑ j, w z j * mono (m+k) (f (p j + R.val z * b i))) =
      ∑ r ∈ range (k+1), mono r (R.val z * f (b i)) * level p w f (m+(k-r)) z := by
  simp only [map_add, R.map]
  exact Mass.shift (w z) (fun j => f (p j)) m k _ (fun r hr => hm f r hr z)

omit [Fintype I] [Fintype G] [Fintype J] in
theorem entry (A : I → G) (e : I → ℂ) (R : Rot K G) (d k r : ℕ) (hr : r ≤ k)
    (z : G) (i : I) (x v : ℂ) :
    e i * (wave R d k (z * A i) * (mono r (R.val z * x) * v)) =
      (wave R d (k-r) z * v) *
        (coeff (fun j => R.val (A j)) (twist R A e d) k i * mono r x) := by
  rw [wave_mul, ← wave_sub R d k r hr]
  simp only [mono, mul_pow, coeff, twist, wave]
  ring

/-- A triangular convolution valid at every order. -/
theorem convolution {m : ℕ} (h : Kills R A e b p w) (hm : First p w K m)
    (d : ℕ) (f : ℂ →ₗ[K] ℂ) (k : ℕ) :
    ∑ r ∈ range (k+1), characterSum R p w d m f (k-r) *
      ∑ i, coeff (fun j => R.val (A j)) (twist R A e d) k i * mono r (f (b i)) = 0 := by
  have hh := h.rows (wave R d k) (fun x => mono (m+k) (f x))
  suffices
      (∑ i, ∑ z, e i * (wave R d k (z * A i) *
        ∑ j, w z j * mono (m+k) (f (p j + R.val z * b i)))) =
      ∑ r ∈ range (k+1), characterSum R p w d m f (k-r) *
        ∑ i, coeff (fun j => R.val (A j)) (twist R A e d) k i * mono r (f (b i)) by
    rw [← this, hh]
  calc
    _ = ∑ i, ∑ z, ∑ r ∈ range (k+1),
        (wave R d (k-r) z * level p w f (m+(k-r)) z) *
          (coeff (fun j => R.val (A j)) (twist R A e d) k i * mono r (f (b i))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro z _
      rw [expanded hm f k z i R b, mul_sum, mul_sum]
      apply sum_congr rfl
      intro r hr
      exact entry _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hr)) _ _ _ _
    _ = _ := by
      simp only [characterSum, mul_sum, sum_mul]
      conv_lhs =>
        arg 2
        ext i
        rw [sum_comm]
      rw [sum_comm]

end Ngon.Six.Kernel
