import MomentCut

/-!
# From a paired coordinate system to paired placement data

Both column blocks use the same three unknown moments. If the arbitrary
substitution space is too large, the placements split into pairs having
one common choice of the origin of the prototype.
-/
noncomputable section
namespace Ngon.Six
open Module Finset LinearMap Diagonal MomentCut

namespace PairData
variable {K I : Type*} [Field K] [Fintype I]

omit [Fintype I] in
def west (a : I → K) : I ⊕ I → K := Sum.elim a (fun _ => 0)

omit [Fintype I] in
def east (a : I → K) : I ⊕ I → K := Sum.elim (fun _ => 0) a

omit [Fintype I] in
@[simp] theorem westL (a : I → K) (i : I) : west a (.inl i) = a i := rfl

omit [Fintype I] in
@[simp] theorem westR (a : I → K) (i : I) : west a (.inr i) = 0 := rfl

omit [Fintype I] in
@[simp] theorem eastL (a : I → K) (i : I) : east a (.inl i) = 0 := rfl

omit [Fintype I] in
@[simp] theorem eastR (a : I → K) (i : I) : east a (.inr i) = a i := rfl

omit [Fintype I] in
def coeff (a e : I → K) (n : ℕ) (i : I) : K := e i * (a i)⁻¹ ^ n

def row (embed : (I → K) → I ⊕ I → K) (a e : I → K) : Row K (I ⊕ I) :=
  ⟨embed (coeff a e 1), embed (coeff a e 2), embed (coeff a e 3),
    ∑ i, coeff a e 1 i, ∑ i, coeff a e 2 i, ∑ i, coeff a e 3 i⟩

omit [Fintype I] in
theorem coeff_ne {a e : I → K} (ha : ∀ i, a i ≠ 0) (he : ∀ i, e i ≠ 0) (n : ℕ) (i : I) :
    coeff a e n i ≠ 0 := mul_ne_zero (he i) (pow_ne_zero n (inv_ne_zero (ha i)))

omit [Fintype I] in
theorem coeff_step {a e : I → K} (ha : ∀ i, a i ≠ 0) (n : ℕ) (i : I) :
    coeff a e n i = coeff a e (n+1) i * a i := by
  simp only [coeff, pow_succ, mul_assoc, inv_mul_cancel₀ (ha i), mul_one]

omit [Fintype I] in
theorem coeff_sq {a e : I → K} (ha : ∀ i, a i ≠ 0) (i : I) :
    coeff a e 1 i = coeff a e 3 i * a i ^ 2 := by
  rw [coeff_step ha 1 i, coeff_step ha 2 i, sq, mul_assoc]

theorem weight_two [DecidableEq I] (w : I → K) (i j : I) :
    weight w (Cubic.two K i j) = w i + w j := by
  simp [Cubic.two, map_add, weight_apply, Pi.single_apply, mul_ite]

omit [Fintype I] in
theorem signs {a e : I → K} (ha : ∀ i, a i ≠ 0) (he : ∀ i, e i ≠ 0)
    {i j : I} (hw : coeff a e 1 j = -coeff a e 1 i)
    (hc : coeff a e 3 j = -coeff a e 3 i) :
    (a j = a i ∧ e j = -e i) ∨ (a j = -a i ∧ e j = e i) := by
  have hs : a j ^ 2 = a i ^ 2 := by
    rw [coeff_sq ha j, coeff_sq ha i, hc, neg_mul, neg_inj] at hw
    exact mul_left_cancel₀ (coeff_ne ha he 3 i) hw
  have h₀ : e j = coeff a e 1 j * a j := by simpa [coeff] using
    (coeff_step (e := e) ha 0 j)
  have h₁ : e i = coeff a e 1 i * a i := by simpa [coeff] using
    (coeff_step (e := e) ha 0 i)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · exact Or.inl ⟨h, by rw [h₀, h₁, hw, h, neg_mul]⟩
  · exact Or.inr ⟨h, by rw [h₀, h₁, hw, h, neg_mul_neg]⟩

omit [Fintype I] in
theorem shift {a e : I → K} (ha : ∀ i, a i ≠ 0) (he : ∀ i, e i ≠ 0)
    {i j : I} (hc : coeff a e 3 j = -coeff a e 3 i) {b b' s : K}
    (h : coeff a e 3 i * (b - b') = (coeff a e 2 i + coeff a e 2 j) * s) :
    b' - a j * s = b - a i * s := by
  rw [coeff_step ha 2 i, coeff_step ha 2 j, hc] at h
  apply mul_left_cancel₀ (coeff_ne ha he 3 i)
  linear_combination -h

/-- Consequences in the original list of placements. The scalar v is common
to every pair, and there is at least one pair with opposite angles. -/
structure Paired (a e b : I → K) (F : I → I) (v : K) : Prop where
  invol : Function.Involutive F
  free : ∀ i, F i ≠ i
  angle : ∀ i, (a (F i) = a i ∧ e (F i) = -e i) ∨ (a (F i) = -a i ∧ e (F i) = e i)
  same : ∀ i, b (F i) - a (F i) * v = b i - a i * v
  opposite : ∃ i, a (F i) = -a i

variable [CharZero K] [Infinite K]

theorem realize {a e a' e' : I → K} {U : Submodule K (I ⊕ I → K)}
    (ha : ∀ i, a i ≠ 0) (he : ∀ i, e i ≠ 0)
    (h : Twin U (row west a e) (row east a' e'))
    (ht : Tests U (common (row west a e) (row east a' e')))
    (hd : Fintype.card I + 2 ≤ finrank K U)
    {z : I ⊕ I → K} (hz : z ∈ U) :
    ∃ F v, Paired a e (fun i => z (.inl i)) F v := by
  classical
  obtain ⟨_, hs, hw, l, X, Y, G, _, hg, hm⟩ :=
    mates h ht (by rw [Fintype.card_sum]; omega)
  dsimp only [row] at hm hw hs
  have hex (i : I) : ∃ j : I, G (.inl i) = .inl j := by
    have h₀ := hw _ (hm (.inl i)).2.2.1
    rw [weight_two] at h₀
    cases hj : G (.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      rw [hj, westR, add_zero, westL] at h₀
      exact (coeff_ne ha he 1 i h₀).elim
  choose F hF using hex
  have hi : Function.Involutive F := by
    intro i
    apply Sum.inl.inj (β := I)
    rw [← hF, ← hF, hg]
  have hn (i : I) : F i ≠ i := by
    intro hie
    exact (hm (.inl i)).1 ((hF i).trans (congrArg _ hie))
  have hc (i : I) : coeff a e 3 (F i) = -coeff a e 3 i := by
    have hh := (hm (.inl i)).2.1
    simpa [hF i] using hh
  have angles (i : I) : (a (F i) = a i ∧ e (F i) = -e i) ∨
      (a (F i) = -a i ∧ e (F i) = e i) := by
    apply signs ha he _ (hc i)
    have hh := hw _ (hm (.inl i)).2.2.1
    rw [weight_two, hF, westL, westL] at hh
    exact eq_neg_of_add_eq_zero_right hh
  let v := (∑ i, coeff a e 2 i)⁻¹ * X z
  refine ⟨F, v, hi, hn, angles, ?_, ?_⟩
  · intro i
    apply shift ha he (hc i)
    have hm' := (hm (.inl i)).2.2.2 z hz
    simp only [hF, Pi.sub_apply, westL, Pi.smul_apply, eastL, smul_eq_mul,
      mul_zero, sub_zero, normB, add_zero, zero_mul] at hm'
    dsimp only [v]
    linear_combination hm'
  · by_contra! hall
    apply hs
    refine Finset.sum_involution (fun i _ => F i) ?_ (fun i _ _ => hn i)
      (fun i _ => mem_univ _) (fun i _ => hi i)
    intro i _
    obtain ⟨h₁,h₂⟩ := (angles i).resolve_right (fun hh => hall i hh.1)
    simp [coeff, h₁, h₂]

end PairData
end Ngon.Six
