import Cubic

/-!
# The first three moments on a family of substitutions

After choosing a nonvanishing leading character, the three later coefficients
are only needed on a polynomially dense set. We keep these as witnesses on
that set. Only cleared polynomial identities are used outside it.
-/
noncomputable section
namespace Ngon.Six
open Module Finset LinearMap Diagonal

variable {K I E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The property P suffices for testing polynomial identities on U. -/
def Tests (U : Submodule K E) (P : E → Prop) :=
  ∀ f : E → K, Along f → (∀ x ∈ U, P x → f x = 0) → ∀ x ∈ U, f x = 0

theorem Tests.range [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] E) (P : E → Prop) (g : V → K) (hg : Along g)
    (hne : ∃ v, g v ≠ 0) (h : ∀ v, g v ≠ 0 → P (T v)) : Tests T.range P := by
  intro f hf he x hx
  obtain ⟨v, rfl⟩ := hx
  refine Along.cancel hg (hf.pre T) hne ?_ v
  intro w
  by_cases hn : g w = 0
  · rw [hn, zero_mul]
  rw [he _ ⟨w, rfl⟩ (h w hn), mul_zero]

namespace MomentCut

variable [Fintype I]

def weight (a : I → K) : (I → K) →ₗ[K] K :=
  ∑ i, a i • (LinearMap.proj i : (I → K) →ₗ[K] K)

theorem weight_apply (a x : I → K) : weight a x = ∑ i, a i * x i := by
  simp [weight, LinearMap.sum_apply]

theorem weight_one (a x : I → K) : weight a x = power a 1 x := by
  simp [weight_apply, power]

theorem weight_sub (a b : I → K) (s : K) :
    weight (a - s • b) = weight a - s • weight b := by
  ext x
  simp [weight_apply, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

theorem weight_mul (a : I → K) (s : K) : weight (s • a) = s • weight a := by
  ext x
  simp [weight_apply, mul_sum, mul_assoc]

theorem scale (n : ℕ) (a : I → K) (s : K) (x : I → K) :
    power (s • a) n x = s * power a n x := by
  simp [power, mul_sum, mul_assoc]

theorem dif (n : ℕ) (a b : I → K) (s : K) (x : I → K) :
    power (a - s • b) n x = power a n x - s * power b n x := by
  rw [Cubic.diag_sub, scale]

omit [Fintype I] in
def Complementary (a b : I → K) := ∀ i, (a i ≠ 0 ∧ b i = 0) ∨ (a i = 0 ∧ b i ≠ 0)

omit [Fintype I] in
theorem Complementary.diff {a b : I → K} (h : Complementary a b)
    {s : K} (hs : s ≠ 0) : ∀ i, (a - s • b) i ≠ 0 := by
  intro i
  rcases h i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, hs]

omit [Fintype I] in
theorem Complementary.scaled {a b : I → K} (h : Complementary a b)
    {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) : ∀ i, (s • a - t • b) i ≠ 0 := by
  intro i
  rcases h i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, hs, ht]

omit [Fintype I] in
theorem ratio {x y : K} (h : x = 0 ↔ y = 0) : ∃ l : K, l ≠ 0 ∧ x = l * y := by
  by_cases hy : y = 0
  · exact ⟨1, one_ne_zero, by rw [h.mpr hy, hy, mul_zero]⟩
  exact ⟨x / y, div_ne_zero (mt h.mp hy) hy, (div_mul_cancel₀ _ hy).symm⟩

/-- One of the two lists in the moment equations. Only the first three
orders after the leading order are needed. -/
structure Row (K I : Type*) where
  w : I → K
  b : I → K
  c : I → K
  s₁ : K
  s₂ : K
  s₃ : K

def Row.holds (p : Row K I) (x : I → K) (u v w : K) :=
  p.s₁ * u + weight p.w x = 0 ∧
  2 * p.s₂ * v + 2 * weight p.b x * u + power p.b 2 x = 0 ∧
  6 * p.s₃ * w + 6 * weight p.c x * v + 3 * power p.c 2 x * u + power p.c 3 x = 0

def common (p q : Row K I) (x : I → K) :=
  ∃ u v w : K, p.holds x u v w ∧ q.holds x u v w

/-- Only the following consequences of the conjugate relationship are needed. -/
structure Twin (U : Submodule K (I → K)) (p q : Row K I) : Prop where
  first : p.s₁ = 0 ↔ q.s₁ = 0
  second : p.s₂ = 0 ↔ q.s₂ = 0
  third : p.s₃ = 0 ↔ q.s₃ = 0
  block₂ : Complementary p.b q.b
  block₃ : Complementary p.c q.c
  swap : (∀ x ∈ U, weight p.b x = 0) ↔ (∀ x ∈ U, weight q.b x = 0)

variable [CharZero K] {U : Submodule K (I → K)} {p q : Row K I}

/-- If the first scalar were nonzero, the second-order condition would force
a nondegenerate diagonal quadratic to vanish in too many dimensions. -/
theorem first_zero (h : Twin U p q) (ht : Tests U (common p q))
    (hd : Fintype.card I + 3 ≤ 2 * finrank K U) : p.s₁ = 0 := by
  by_contra hs
  obtain ⟨l, hl, hs₂⟩ := ratio h.second
  let L : (I → K) →ₗ[K] K := (-(p.s₁)⁻¹) • weight p.w
  let b := p.b - l • q.b
  have he : ∀ x ∈ U, power b 2 x + 2 * weight b x * L x = 0 := by
    apply ht _ ((Along.diagonal b 2).add (((Along.const (2 : K)).mul
      (Along.linear (weight b))).mul (Along.linear L)))
    rintro x _ ⟨u,v,w,hp,hq⟩
    have hu : L x = u := by
      change -(p.s₁)⁻¹ * weight p.w x = u
      rw [eq_neg_of_add_eq_zero_right hp.1, neg_mul_neg, inv_mul_cancel_left₀ hs]
    rw [hu]
    dsimp only [b]
    rw [dif, weight_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hb := hp.2.1
    rw [hs₂] at hb
    linear_combination hb - l * hq.2.1
  obtain ⟨x, hx, hn⟩ := Cubic.misses_slice L (h.block₂.diff hl) hd
  have hh := he x hx.1
  rw [LinearMap.mem_ker.mp hx.2, mul_zero, add_zero] at hh
  exact hn hh

omit [CharZero K] in
theorem first_relation (ht : Tests U (common p q)) (hp : p.s₁ = 0) :
    ∀ x ∈ U, weight p.w x = 0 := by
  refine ht _ (Along.linear (weight p.w)) ?_
  rintro x _ ⟨u,v,w,h₁,_⟩
  simpa [hp] using h₁.1

omit [CharZero K] [Fintype I] in
theorem parallel (A B : (I → K) →ₗ[K] K)
    (h : (∀ x ∈ U, A x = 0) ↔ (∀ x ∈ U, B x = 0))
    (h₀ : ∀ x ∈ U ⊓ (A - B).ker, B x = 0) :
    ∃ l : K, l ≠ 0 ∧ ∀ x ∈ U, A x = l * B x := by
  by_cases hb : ∀ x ∈ U, B x = 0
  · exact ⟨1, one_ne_zero, fun x hx => by rw [hb x hx, h.mpr hb x hx, mul_zero]⟩
  have ha := mt h.mp hb
  push Not at hb ha
  obtain ⟨x, hx, hn⟩ := hb
  have cross : ∀ y ∈ U, A y * B x = A x * B y := by
    intro y hy
    have hz := h₀ ((A x - B x) • y - (A y - B y) • x)
      ⟨U.sub_mem (U.smul_mem _ hy) (U.smul_mem _ hx), LinearMap.mem_ker.mpr (by
        simp only [LinearMap.sub_apply, map_sub, map_smul, smul_eq_mul]
        ring)⟩
    simp only [map_sub, map_smul, smul_eq_mul] at hz
    linear_combination -hz
  obtain ⟨y, hy, hny⟩ := ha
  have hn' : A x ≠ 0 := by
    intro hax
    have hxy := cross y hy
    rw [hax, zero_mul] at hxy
    exact (mul_ne_zero hny hn) hxy
  refine ⟨A x / B x, div_ne_zero hn' hn, fun y hy => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  exact cross y hy

/-- The next scalar must be nonzero. In the independent case it suffices
to work where the two linear parts coincide. -/
theorem second_nonzero [Infinite K] (h : Twin U p q) (ht : Tests U (common p q))
    (hd : Fintype.card I + 3 ≤ 2 * finrank K U) : p.s₂ ≠ 0 := by
  intro hs
  have hs' := h.second.mp hs
  let A := weight p.b
  let B := weight q.b
  by_cases hz : ∀ x ∈ U ⊓ (A - B).ker, B x = 0
  · obtain ⟨l, hl, hpq⟩ := parallel A B h.swap hz
    have he : ∀ x ∈ U, power (p.b - l • q.b) 2 x = 0 := by
      apply ht _ (Along.diagonal _ 2)
      rintro x hx ⟨u,v,w,hu,hv⟩
      have h₁ := hu.2.1
      have h₂ := hv.2.1
      have heq : weight p.b x = l * weight q.b x := hpq x hx
      rw [hs, heq] at h₁
      rw [hs'] at h₂
      rw [dif]
      linear_combination h₁ - l * h₂
    have := half (h.block₂.diff hl) he
    omega
  push Not at hz
  have hcross : ∀ x ∈ U, B x * power p.b 2 x - A x * power q.b 2 x = 0 := by
    apply ht _ (((Along.linear B).mul (Along.diagonal p.b 2)).sub
      ((Along.linear A).mul (Along.diagonal q.b 2)))
    rintro x _ ⟨u,v,w,hu,hv⟩
    have h₁ := hu.2.1
    have h₂ := hv.2.1
    rw [hs] at h₁
    rw [hs'] at h₂
    dsimp only [A, B]
    linear_combination weight q.b x * h₁ - weight p.b x * h₂
  have he : ∀ x ∈ U ⊓ (A - B).ker, power (p.b - (1 : K) • q.b) 2 x = 0 := by
    apply Along.cancel_on _ (Along.linear B) (Along.diagonal _ 2) hz
    intro x hx
    have hx' : A x = B x := sub_eq_zero.mp hx.2
    rw [dif, one_mul, mul_sub]
    simpa only [hx'] using hcross x hx.1
  obtain ⟨x, hx, hn⟩ := Cubic.misses_slice (A - B) (h.block₂.diff one_ne_zero) hd
  exact hn (he x hx)

omit [CharZero K] [Fintype I] in
def normB (p : Row K I) : I → K := p.s₂⁻¹ • p.b

omit [CharZero K] in
theorem normalized {x : I → K} {u v w : K} (h : p.holds x u v w) (hn : p.s₂ ≠ 0) :
    2 * v + 2 * weight (normB p) x * u + power (normB p) 2 x = 0 := by
  unfold normB
  rw [weight_mul, LinearMap.smul_apply, smul_eq_mul, scale]
  apply (mul_left_cancel₀ hn)
  rw [mul_zero]
  calc
    _ = 2 * p.s₂ * v + 2 * weight p.b x * u + power p.b 2 x := by
      field_simp
    _ = 0 := h.2.1

omit [CharZero K] [Fintype I] in
theorem eliminate {A D C B E R P u v : K}
    (hp : 2 * v + 2 * A * u + B = 0) (hq : 2 * v + 2 * D * u + E = 0)
    (hc : 6 * C * v + 3 * R * u + P = 0) :
    2 * (A-D) * (P - 3 * E * C) = 3 * (B-E) * (R - 2 * D * C) := by
  linear_combination 2 * (A-D) * (hc - 3 * C * hq) - 3 * (R - 2 * D * C) * (hp - hq)

omit [CharZero K] in
theorem identity {l : K} (hl : p.s₃ = l * q.s₃)
    (hp : p.s₂ ≠ 0) (hq : q.s₂ ≠ 0) (ht : Tests U (common p q)) :
    Cubic.Identity U (weight (normB p)) (weight (normB q))
      (weight (p.c - l • q.c)) (normB p) (normB q) (p.c - l • q.c) := by
  let b := normB p
  let d := normB q
  let c := p.c - l • q.c
  have left := (((Along.const (2 : K)).mul ((Along.linear (weight b)).sub
    (Along.linear (weight d)))).mul ((Along.diagonal c 3).sub
    (((Along.const (3 : K)).mul (Along.diagonal d 2)).mul (Along.linear (weight c)))))
  have right := (((Along.const (3 : K)).mul ((Along.diagonal b 2).sub (Along.diagonal d 2))).mul
    ((Along.diagonal c 2).sub (((Along.const (2 : K)).mul (Along.linear (weight d))).mul
      (Along.linear (weight c)))))
  intro x hx
  apply sub_eq_zero.mp
  refine ht _ (left.sub right) ?_ x hx
  rintro y _ ⟨u,v,w,hu,hv⟩
  apply sub_eq_zero.mpr
  refine eliminate (normalized hu hp) (normalized hv hq) ?_
  dsimp only [c]
  rw [dif, dif, weight_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hz := hu.2.2
  rw [hl] at hz
  linear_combination hz - l * hv.2.2

omit [CharZero K] in
theorem norm_diff (h : Twin U p q) (hp : p.s₂ ≠ 0) :
    ∀ i, (normB p - normB q) i ≠ 0 :=
  h.block₂.scaled (inv_ne_zero hp) (inv_ne_zero (mt h.second.mpr hp))

theorem distinct (h : Twin U p q) (ht : Tests U (common p q))
    (hd : Fintype.card I + 3 ≤ 2 * finrank K U) (hp : p.s₂ ≠ 0) :
    ∃ x ∈ U, weight (normB p) x - weight (normB q) x ≠ 0 := by
  by_contra! hz
  have he : ∀ x ∈ U, power (normB p - normB q) 2 x = 0 := by
    apply ht _ (Along.diagonal _ 2)
    rintro x hx ⟨u,v,w,h₁,h₂⟩
    have hq := mt h.second.mpr hp
    rw [Cubic.diag_sub]
    linear_combination normalized h₁ hp - normalized h₂ hq - 2 * u * hz x hx
  have := half (norm_diff h hp) he
  omega

/-- Consequence of the first three moment equations for both signed lists.
This is an involution of the coordinates, valid on the original subspace. -/
theorem mates [DecidableEq I] [Infinite K] (h : Twin U p q)
    (ht : Tests U (common p q)) (hd : Fintype.card I + 4 ≤ 2 * finrank K U) :
    p.s₁ = 0 ∧ p.s₂ ≠ 0 ∧ (∀ x ∈ U, weight p.w x = 0) ∧
    ∃ (l : K) (X Y : (I → K) →ₗ[K] K) (F : I → I), l ≠ 0 ∧ Function.Involutive F ∧
      let c := p.c - l • q.c
      ∀ i, F i ≠ i ∧ c (F i) = -c i ∧ Cubic.two K i (F i) ∈ U ∧
      ∀ z ∈ U, c i * (z i - z (F i)) =
        (normB p i + normB p (F i)) * X z + (normB q i + normB q (F i)) * Y z := by
  have hd' : Fintype.card I + 3 ≤ 2 * finrank K U := by omega
  have hp := first_zero h ht hd'
  have hb := second_nonzero h ht hd'
  obtain ⟨l, hl, hs⟩ := ratio h.third
  obtain ⟨X,Y,F,hi,hf⟩ := Cubic.rigid (h.block₃.diff hl) (norm_diff h hb) hd
    (distinct h ht hd' hb) (identity hs hb (mt h.second.mpr hb) ht)
  exact ⟨hp,hb,first_relation ht hp,l,X,Y,F,hl,hi,hf⟩

end MomentCut
end Ngon.Six
