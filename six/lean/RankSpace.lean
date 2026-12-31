import Largest
import Mathlib.Analysis.Real.Cardinality

/-!
# Dimension of the translation space

The finite kernel bound is applied to the span over the field of rotations.
A zero translation permits a change of origin introducing two independent
coordinates, which improves the bound by two.
-/
noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module LinearMap Submodule

variable {K : Subfield ℂ} {G I J : Type*} [CommGroup G] [Fintype G] [Fintype I] [Fintype J]

def entries (b : I → ℂ) : I ⊕ I → ℂ := Sum.elim b (fun i => conj (b i))

def translations (K : Subfield ℂ) (b : I → ℂ) :=
  Submodule.span K (Set.range (entries b))

instance finiteTranslations (K : Subfield ℂ) (b : I → ℂ) :
    FiniteDimensional K (translations K b) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

omit [Fintype I] in
theorem member (K : Subfield ℂ) (b : I → ℂ) (i : I ⊕ I) :
    entries b i ∈ translations K b := Submodule.subset_span ⟨i,rfl⟩

omit [Fintype I] in
theorem coordinate (b : I → ℂ) (i : I ⊕ I) (f : ℂ →ₗ[K] ℂ) :
    coords K b f i = f (entries b i) := by cases i <;> rfl

theorem compare_dim (K : Subfield ℂ) (b : I → ℂ) :
    finrank K (translations K b) ≤ finrank ℂ (coords K b).range := by
  let V := translations K b
  let v : I ⊕ I → V := fun j => ⟨entries b j, member K b j⟩
  let T : (V →ₗ[K] ℂ) →ₗ[ℂ] (I ⊕ I → ℂ) :=
    LinearMap.pi fun j => LinearMap.applyₗ' ℂ (v j)
  have hi : Function.Injective T := by
    intro f g h
    obtain ⟨f', hf⟩ := LinearMap.exists_extend f
    obtain ⟨g', hg⟩ := LinearMap.exists_extend g
    have hh : Set.EqOn f' g' (Set.range (entries b)) := by
      rintro _ ⟨i,rfl⟩
      change (f'.comp V.subtype) (v i) = (g'.comp V.subtype) (v i)
      rw [hf,hg]
      exact congrFun h i
    rw [← hf, ← hg]
    ext x
    exact LinearMap.eqOn_span hh x.property
  have hl : T.range ≤ (coords K b).range := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg⟩ := LinearMap.exists_extend f
    refine ⟨g, ?_⟩
    funext i
    rw [coordinate]
    exact DFunLike.congr_fun hg (v i)
  let E : (Fin (finrank K V) → ℂ) ≃ₗ[ℂ] (V →ₗ[K] ℂ) := (finBasis K V).constr ℂ
  have hd := LinearEquiv.finrank_eq E
  rw [finrank_pi, Fintype.card_fin] at hd
  have hr := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi, ← hd] at hr
  exact hr

/-- A finite-dimensional space over a countable field cannot contain an
injectively parametrized real line. -/
theorem escape (K : Subfield ℂ) [Countable K] (V : Submodule K ℂ)
    [FiniteDimensional K V] (e : ℝ → ℂ) (he : Function.Injective e) :
    ∃ r : ℝ, e r ∉ V := by
  by_contra! h
  let f : ℝ → V := fun x => ⟨e x, h x⟩
  have hf : Function.Injective f := fun _ _ hh => he (congrArg Subtype.val hh)
  have hg := ((finBasis K V).equivFun.injective.comp hf)
  exact not_countable hg.countable

theorem two_extra (K : Subfield ℂ) [Countable K] (V : Submodule K ℂ)
    [FiniteDimensional K V] :
    ∃ v : ℂ, ∀ U : Submodule K ℂ, ∀ [FiniteDimensional K U],
    V ≤ U → v ∈ U → conj v ∈ U → finrank K V + 2 ≤ finrank K U := by
  obtain ⟨r,hr⟩ := escape K V (fun x : ℝ => ↑x) Complex.ofReal_injective
  let W := V ⊔ Submodule.span K {(r : ℂ)}
  have hvw : V < W := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro hh
    exact hr (hh (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨s, hs⟩ := escape K W (fun x : ℝ => (x : ℂ) * Complex.I)
    (fun _ _ h => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h))
  refine ⟨(r : ℂ) + s * Complex.I, ?_⟩
  intro U _ hu hv hc
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg] at hc
  have hur : (r : ℂ) ∈ U := by
    have hh := U.smul_mem (1+1 : K)⁻¹ (U.add_mem hv hc)
    rw [Subfield.smul_def, smul_eq_mul] at hh
    push_cast at hh
    convert hh using 1
    ring
  have hus : (s : ℂ) * Complex.I ∈ U := by
    simpa using U.sub_mem hv hur
  have hwu : W < U := by
    apply lt_of_le_not_ge
    · exact sup_le hu (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hur))
    exact fun hh => hs (hh hus)
  have h₁ := Submodule.finrank_lt_finrank_of_lt hvw
  have h₂ := Submodule.finrank_lt_finrank_of_lt hwu
  omega

omit [Fintype G] in
theorem mem_turn (R : Rot K G) (V : Submodule K ℂ) (g : G) {x : ℂ}
    (hx : x ∈ V) : R.val g * x ∈ V := V.smul_mem (⟨R.val g,R.mem g⟩ : K) hx

omit [Fintype G] [Fintype I] in
theorem keeps (R : Rot K G) (A : I → G) {b : I → ℂ} {i : I} (hi : b i = 0)
    (v : ℂ) :
    let U := translations K (recenter R A b v)
    translations K b ≤ U ∧ v ∈ U ∧ conj v ∈ U := by
  intro U
  have hv : v ∈ U := by
    have hx : b i - R.val (A i) * v ∈ U := member K (recenter R A b v) (.inl i)
    rw [hi, zero_sub] at hx
    have h := mem_turn R U (A i)⁻¹ (U.neg_mem hx)
    rw [neg_neg, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h
    exact h
  have hc : conj v ∈ U := by
    have hx : conj (b i - R.val (A i) * v) ∈ U := member K (recenter R A b v) (.inr i)
    rw [hi, zero_sub, map_neg, map_mul, R.star] at hx
    have h := mem_turn R U (A i) (U.neg_mem hx)
    rw [neg_neg, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h
    exact h
  refine ⟨Submodule.span_le.mpr ?_, hv, hc⟩
  rintro _ ⟨j,rfl⟩
  cases j with
  | inl j =>
    have hx : b j - R.val (A j) * v ∈ U := member K (recenter R A b v) (.inl j)
    have hh := U.add_mem hx (mem_turn R U (A j) hv)
    rw [sub_add_cancel] at hh
    exact hh
  | inr j =>
    have hx : conj (b j - R.val (A j) * v) ∈ U := member K (recenter R A b v) (.inr j)
    rw [map_sub, map_mul, R.star] at hx
    have hh := U.add_mem hx (mem_turn R U (A j)⁻¹ hc)
    rw [sub_add_cancel] at hh
    exact hh

/-- The common-kernel rank lemma. A single nonzero finite array annihilating
both signed placement matrices against every endpoint test forces the
translation span over the countable rotation field to have dimension strictly
less than the number of placements, provided one translation is zero. -/
theorem rank_bound [Countable K] {R : Rot K G} {A : I → G} {e b : I → ℂ}
    {p : J → ℂ} {w : G → J → ℂ}
    (hp : Function.Injective p) (hw : ∃ z j, w z j ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hb : ∃ i, b i = 0)
    (h : Kills R A e b p w)
    (h' : Kills R (fun j => (A j)⁻¹) e (fun j => conj (b j)) p w) :
    finrank K (translations K b) < Fintype.card I := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨v,hv⟩ := two_extra K (translations K b)
  obtain ⟨hle,hu,hc⟩ := keeps R A hi v
  have h₁ := hv _ hle hu hc
  have h₂ := compare_dim K (recenter R A b v)
  have h₃ : Kills R (fun j => (A j)⁻¹) e (fun j => conj (recenter R A b v j)) p w := by
    have heq : (fun j => conj (recenter R A b v j)) =
        recenter R (fun j => (A j)⁻¹) (fun j => conj (b j)) (conj v) := by
      funext j
      simp only [recenter, map_sub, map_mul, R.star]
    rw [heq]
    exact h'.recentered (conj v)
  have h₄ := dimension hp hw he (h.recentered v) h₃
  omega

end Ngon.Six.Kernel
