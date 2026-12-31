import Kernel

/-!
# Character probes of finite endpoint equations

Choose a single nonzero lowest moment and a power character detecting it.
The resulting leading coefficient suffices to test polynomial identities
on the entire subspace of translations and their conjugates.
-/
noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module Finset Mass PairData MomentCut

variable {K : Subfield ℂ} {G I J : Type*} [CommGroup G]

def eval (K : Subfield ℂ) (x : ℂ) : (ℂ →ₗ[K] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ' ℂ x

@[simp] theorem eval_apply (K : Subfield ℂ) (x : ℂ) (f : ℂ →ₗ[K] ℂ) :
    eval K x f = f x := rfl

def coords (K : Subfield ℂ) (b : I → ℂ) : (ℂ →ₗ[K] ℂ) →ₗ[ℂ] (I ⊕ I → ℂ) :=
  LinearMap.pi (Sum.elim (fun i => eval K (b i)) (fun i => eval K (conj (b i))))

@[simp] theorem coords_left (b : I → ℂ) (f : ℂ →ₗ[K] ℂ) (i : I) :
    coords K b f (.inl i) = f (b i) := rfl

@[simp] theorem coords_right (b : I → ℂ) (f : ℂ →ₗ[K] ℂ) (i : I) :
    coords K b f (.inr i) = f (conj (b i)) := rfl

variable (R : Rot K G) [Fintype G] [Fintype J]

omit [Fintype G] [CommGroup G] in
theorem level_reg (p : J → ℂ) (w : G → J → ℂ) (n : ℕ) (z : G) :
    Along (fun f : ℂ →ₗ[K] ℂ => level p w f n z) := by
  unfold level Mass.moment Mass.mono
  simp only [div_eq_mul_inv]
  refine Along.sum univ (F := fun j (f : ℂ →ₗ[K] ℂ) =>
    w z j * (f (p j) ^ n * (n.factorial : ℂ)⁻¹)) ?_
  intro j
  exact (Along.const _).mul (((Along.linear (eval K (p j))).pow n).mul (Along.const _))

theorem reg (p : J → ℂ) (w : G → J → ℂ) (d m k : ℕ) :
    Along (fun f => characterSum R p w d m f k) := by
  unfold characterSum
  refine Along.sum univ (F := fun z (f : ℂ →ₗ[K] ℂ) =>
    wave R d k z * level p w f (m + k) z) ?_
  exact fun z => (Along.const _).mul (level_reg _ _ _ _)

theorem probe {p : J → ℂ} (hp : Function.Injective p) {w : G → J → ℂ}
    (hw : ∃ z j, w z j ≠ 0) :
    ∃ m d, First p w K m ∧ ∃ f, characterSum R p w d m f 0 ≠ 0 := by
  classical
  obtain ⟨z,j,h⟩ := hw
  have hex : ∃ m, ∃ (f : ℂ →ₗ[K] ℂ) (x : G), level p w f m x ≠ 0 := by
    obtain ⟨m,hm⟩ := Mass.moment_ne hp h
    exact ⟨m, LinearMap.id, z, hm⟩
  obtain ⟨f,x,hx⟩ := Nat.find_spec hex
  obtain ⟨d,hd⟩ := Mass.detect R.inj (w := level p w f (Nat.find hex)) hx
  refine ⟨Nat.find hex, d, ?_, f, ?_⟩
  · intro g n hn y
    by_contra h'
    exact Nat.not_le.mpr hn (Nat.find_min' hex ⟨g,y,h'⟩)
  simpa only [characterSum, Nat.add_zero, wave, pow_zero, mul_one,
    mul_comm (_ ^ d) (level p w f (Nat.find hex) _)] using hd

omit [Fintype G] in
def swap (R : Rot K G) (f : ℂ →ₗ[K] ℂ) : ℂ →ₗ[K] ℂ where
  toFun x := conj (f (conj x))
  map_add' x y := by simp
  map_smul' c x := by
    have h := f.map_smul (⟨conj c, R.closed c c.2⟩ : K) (conj x)
    simp only [Subfield.smul_def, smul_eq_mul] at h
    simp [Subfield.smul_def, h]

omit [Fintype G] in
@[simp] theorem swap_apply (R : Rot K G) (f : ℂ →ₗ[K] ℂ) (x : ℂ) :
    swap R f x = conj (f (conj x)) := rfl

omit [Fintype G] in
theorem conj_coeff {e : I → ℂ} (he : ∀ i, e i = 1 ∨ e i = -1) (A : I → G)
    (d k : ℕ) (i : I) :
    conj (coeff (fun j => R.val (A j)) (twist R A e d) k i) =
      coeff (fun j => R.val ((A j)⁻¹)) (twist R (fun j => (A j)⁻¹) e d) k i := by
  rcases he i with h|h <;> simp [coeff, twist, R.star, h]

variable [Fintype I]

theorem weight_west (a : I → ℂ) (z : I ⊕ I → ℂ) :
    weight (west a) z = ∑ i, a i * z (.inl i) := by
  simp [weight_apply, Fintype.sum_sum_type]

theorem weight_east (a : I → ℂ) (z : I ⊕ I → ℂ) :
    weight (east a) z = ∑ i, a i * z (.inr i) := by
  simp [weight_apply, Fintype.sum_sum_type]

omit [Fintype G] in
theorem twins {e : I → ℂ} (he : ∀ i, e i = 1 ∨ e i = -1)
    (A : I → G) (b : I → ℂ) (d : ℕ) :
    Twin (coords K b).range
      (row west (fun i => R.val (A i)) (twist R A e d))
      (row east (fun i => R.val (A i)⁻¹) (twist R (fun i => (A i)⁻¹) e d)) := by
  let p := coeff (fun i => R.val (A i)) (twist R A e d)
  let q := coeff (fun i => R.val (A i)⁻¹) (twist R (fun i => (A i)⁻¹) e d)
  have hc (k i) : conj (p k i) = q k i := conj_coeff R he A d k i
  have hsum (k) : (∑ i, p k i) = 0 ↔ (∑ i, q k i) = 0 := by
    rw [← show conj (∑ i, p k i) = ∑ i, q k i by rw [map_sum]; simp only [hc]]
    constructor
    · intro h; rw [h, map_zero]
    · intro h
      have hh := congrArg (starRingEnd ℂ) h
      rw [starRingEnd_self_apply, map_zero] at hh
      exact hh
  have hn (k i) : p k i ≠ 0 := by
    apply coeff_ne (fun j => R.ne (A j))
    intro j
    unfold twist
    exact mul_ne_zero (by rcases he j with h|h <;> simp [h]) (pow_ne_zero d (R.ne _))
  have hb (k) : Complementary (west (p k)) (east (q k)) := by
    rintro (i | i)
    · exact Or.inl ⟨hn k i, rfl⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [eastR, ← hc]
      simpa using hn k i
  have hc₁ (f : ℂ →ₗ[K] ℂ) :
      conj (weight (west (p 2)) (coords K b (swap R f))) = weight (east (q 2)) (coords K b f) := by
    simp only [weight_west, weight_east, coords_left, coords_right, swap_apply, map_sum, map_mul,
      hc, starRingEnd_self_apply]
  have hc₂ (f : ℂ →ₗ[K] ℂ) :
      conj (weight (west (p 2)) (coords K b f)) = weight (east (q 2)) (coords K b (swap R f)) := by
    simp only [weight_west, weight_east, coords_left, coords_right, swap_apply, map_sum, map_mul,
      hc, starRingEnd_self_apply]
  refine ⟨hsum 1, hsum 2, hsum 3, hb 2, hb 3, ?_⟩
  change (∀ x ∈ (coords K b).range, weight (west (p 2)) x = 0) ↔
    (∀ x ∈ (coords K b).range, weight (east (q 2)) x = 0)
  constructor
  · rintro h _ ⟨f,rfl⟩
    rw [← hc₁, h _ ⟨_,rfl⟩, map_zero]
  · rintro h _ ⟨f,rfl⟩
    have hh := hc₂ f
    rw [h _ ⟨_,rfl⟩] at hh
    simpa using hh

end Ngon.Six.Kernel
