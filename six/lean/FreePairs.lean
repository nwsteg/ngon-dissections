import Extract

/-!
# Independence after recentering

The paired coordinate space is bounded in dimension without introducing a
quotient type of unordered pairs. A large-rank input then permits arbitrary
independent substitutions on the recentered pairs in both coordinate blocks.
-/
noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module LinearMap PairData

variable {I J : Type*} [Fintype I] [Fintype J]

def fixed (F : J → J) : Submodule ℂ (J → ℂ) where
  carrier := {x | ∀ j, x (F j) = x j}
  add_mem' := by
    intro x y hx hy j
    exact congrArg₂ (· + ·) (hx j) (hy j)
  zero_mem' _ := rfl
  smul_mem' := by
    intro a x hx j
    exact congrArg (a * ·) (hx j)

theorem fixed_dim {F : J → J} (hf : Function.Involutive F) (hn : ∀ j, F j ≠ j) :
    2 * finrank ℂ (fixed F) ≤ Fintype.card J := by
  let order := Fintype.equivFin J
  let s (j : J) : ℂ := if order j < order (F j) then 1 else 0
  have hs (j : J) : s j ≠ s (F j) := by
    have ne := order.injective.ne (hn j)
    rcases lt_or_gt_of_ne ne with h|h
    · simp [s, hf j, h, not_lt.mpr h.le]
    · simp [s, hf j, h, not_lt.mpr h.le]
  let W := fixed F
  let L : W × W →ₗ[ℂ] (J → ℂ) :=
    W.subtype.coprod ((LinearMap.mulLeft ℂ s).comp W.subtype)
  have hl : Function.Injective L := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have he (j : J) : x.val j + s j * y.val j = x'.val j + s j * y'.val j :=
      congrFun h j
    have hy : y = y' := by
      ext j
      have ee := he (F j)
      rw [x.property j, x'.property j, y.property j, y'.property j] at ee
      apply mul_left_cancel₀ (sub_ne_zero.mpr (hs j))
      linear_combination he j - ee
    subst y'
    have hx : x = x' := by
      ext j
      exact add_right_cancel (he j)
    rw [hx]
  have hh := LinearMap.finrank_le_finrank_of_injective hl
  rw [finrank_prod, finrank_pi] at hh
  simpa only [two_mul] using hh

variable {K : Subfield ℂ} {G : Type*} [CommGroup G] (R : Rot K G)

def recenter (A : I → G) (b : I → ℂ) (v : ℂ) (i : I) := b i - R.val (A i) * v

/-- Two scalar directions suffice for the change of origin. -/
def extra (A : I → G) : ℂ × ℂ →ₗ[ℂ] (I ⊕ I → ℂ) where
  toFun t := Sum.elim (fun i => R.val (A i) * t.1) (fun i => conj (R.val (A i)) * t.2)
  map_add' t u := by ext i; cases i <;> simp [mul_add]
  map_smul' a t := by ext i; cases i <;> simp <;> ring

theorem recenter_dim (A : I → G) (b : I → ℂ) (v : ℂ) :
    finrank ℂ (coords K b).range ≤ finrank ℂ (coords K (recenter R A b v)).range + 2 := by
  let W := (coords K (recenter R A b v)).range
  have h : (coords K b).range ≤ W ⊔ (extra R A).range := by
    rintro _ ⟨f,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨f,rfl⟩, _, ⟨(f v, f (conj v)), rfl⟩, ?_⟩
    ext i
    cases i with
    | inl i =>
      change f (b i - R.val (A i) * v) + R.val (A i) * f v = f (b i)
      rw [map_sub, R.map, sub_add_cancel]
    | inr i =>
      change f (conj (b i - R.val (A i) * v)) + conj (R.val (A i)) * f (conj v) = f (conj (b i))
      rw [map_sub, map_mul, R.star, map_sub, R.map, sub_add_cancel]
  have h₁ := Submodule.finrank_mono h
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq W (extra R A).range
  have h₃ := (extra R A).finrank_range_le
  rw [finrank_prod, finrank_self] at h₃
  change _ ≤ finrank ℂ W + 2
  omega

variable {R} {A : I → G} {b : I → ℂ} {F : I → I} {v : ℂ}
  {e : I → ℂ}

theorem onto (h : Paired (fun i => R.val (A i)) e b F v)
    (hd : Fintype.card I + 2 ≤ finrank ℂ (coords K b).range) :
    (coords K (recenter R A b v)).range = fixed (Sum.map F F) := by
  have hi : Function.Involutive (Sum.map F F) := by
    rintro (i|i) <;> simp [h.invol i]
  have hn : ∀ j : I ⊕ I, Sum.map F F j ≠ j := by
    rintro (i|i) <;> simp [h.free i]
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩ (i|i)
    · exact congrArg f (h.same i)
    · exact congrArg f (congrArg (starRingEnd ℂ) (h.same i))
  · have h₁ := fixed_dim hi hn
    rw [Fintype.card_sum] at h₁
    have h₂ := recenter_dim R A b v
    omega

omit [Fintype I] in
def selected [DecidableEq I] (F : I → I) (i : I) (a : ℂ) (j : I) : ℂ :=
  if j = i ∨ j = F i then a else 0

theorem single_pair [DecidableEq I] (h : Paired (fun j => R.val (A j)) e b F v)
    (hd : Fintype.card I + 2 ≤ finrank ℂ (coords K b).range) (i : I) (a : ℂ) :
    ∃ f : ℂ →ₗ[K] ℂ, ∀ j,
      f (recenter R A b v j) = selected F i a j ∧
      f (conj (recenter R A b v j)) = -selected F i a j := by
  let x : I ⊕ I → ℂ := Sum.elim (selected F i a) (fun j => -selected F i a j)
  have hsel (j : I) : selected F i a (F j) = selected F i a j := by
    have he : F j = i ↔ j = F i := by
      constructor
      · intro hh
        rw [← hh, h.invol j]
      · intro hh
        rw [hh, h.invol i]
    simp only [selected, h.invol.injective.eq_iff, he, or_comm]
  have hx : x ∈ (coords K (recenter R A b v)).range := by
    rw [onto h hd]
    rintro (j|j)
    · exact hsel j
    · exact congrArg Neg.neg (hsel j)
  obtain ⟨f,hf⟩ := hx
  exact ⟨f, fun j => ⟨congrFun hf (.inl j), congrFun hf (.inr j)⟩⟩

end Ngon.Six.Kernel
