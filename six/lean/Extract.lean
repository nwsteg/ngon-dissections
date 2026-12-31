import Probe

/-!
# From a common finite left kernel to paired placements

This combines the finite moment identities with the quadratic and cubic
argument. The construction uses one common shift, irrespective of the
number of positions and rows in the initial formal vector.
-/
noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module Finset Mass PairData MomentCut Diagonal

variable {K : Subfield ℂ} {G I J : Type*} [CommGroup G] [Fintype G]
  [Fintype I] [Fintype J]

/-- Divide through by the first nonzero character sum only on the set
where that division makes sense. -/
theorem extract {embed : (I → ℂ) → I ⊕ I → ℂ}
    {z : I ⊕ I → ℂ} {x a e : I → ℂ} {Y : ℕ → ℂ}
    (h : ∀ (c : I → ℂ) (r : ℕ), power (embed c) r z = ∑ i, c i * x i ^ r)
    (hY : Y 0 ≠ 0)
    (hs : ∀ k, ∑ r ∈ range (k+1), Y (k-r) * ∑ i, coeff a e k i * mono r (x i) = 0) :
    (row embed a e).holds z (Y 1 / Y 0) (Y 2 / Y 0) (Y 3 / Y 0) := by
  have hh (k r : ℕ) :
      (∑ i, coeff a e k i * mono r (x i)) = power (embed (coeff a e k)) r z / r.factorial := by
    rw [h]
    simp only [mono, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  have h₁ := hs 1
  have h₂ := hs 2
  have h₃ := hs 3
  simp only [sum_range_succ, sum_range_zero, zero_add, hh] at h₁ h₂ h₃
  norm_num [Nat.factorial, show ∀ v, power (embed v) 0 z = ∑ i, v i by
      intro v; simp [h]] at h₁ h₂ h₃
  unfold MomentCut.Row.holds
  dsimp only [row]
  simp only [weight_one]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination h₁
  · field_simp
    linear_combination 2 * h₂
  · field_simp
    linear_combination 6 * h₃

theorem power_west (c : I → ℂ) (z : I ⊕ I → ℂ) (r : ℕ) :
    power (west c) r z = ∑ i, c i * z (.inl i) ^ r := by
  simp [power, Fintype.sum_sum_type]

theorem power_east (c : I → ℂ) (z : I ⊕ I → ℂ) (r : ℕ) :
    power (east c) r z = ∑ i, c i * z (.inr i) ^ r := by
  simp [power, Fintype.sum_sum_type]

variable {R : Rot K G} {A : I → G} {e b : I → ℂ} {p : J → ℂ} {w : G → J → ℂ}

/-- Both orientations share all four character sums. -/
theorem dense {m d : ℕ} (h : Kills R A e b p w)
    (h' : Kills R (fun i => (A i)⁻¹) e (fun i => conj (b i)) p w)
    (hm : First p w K m) (hne : ∃ f, characterSum R p w d m f 0 ≠ 0) :
    Tests (coords K b).range
      (common (row west (fun i => R.val (A i)) (twist R A e d))
        (row east (fun i => R.val (A i)⁻¹) (twist R (fun i => (A i)⁻¹) e d))) := by
  apply Tests.range _ _ _ (reg R p w d m 0) hne
  intro f hf
  let Y := characterSum R p w d m f
  refine ⟨Y 1 / Y 0, Y 2 / Y 0, Y 3 / Y 0, ?_, ?_⟩
  · exact extract (fun c r => power_west c (coords K b f) r) hf (convolution h hm d f)
  · exact extract (fun c r => power_east c (coords K b f) r) hf (convolution h' hm d f)

/-- Paired placement data forced by the common kernel and the large-rank
hypothesis. All order and dimension bounds refer to the list of placements,
not the support of the vector. -/
theorem force (hp : Function.Injective p) (hw : ∃ z j, w z j ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (h : Kills R A e b p w)
    (h' : Kills R (fun i => (A i)⁻¹) e (fun i => conj (b i)) p w)
    (hd : Fintype.card I + 2 ≤ finrank ℂ (coords K b).range) :
    ∃ d F v, Paired (fun i => R.val (A i)) (twist R A e d) b F v := by
  obtain ⟨m,d,hm,hne⟩ := probe R hp hw
  have hn (i : I) : twist R A e d i ≠ 0 :=
    mul_ne_zero (by rcases he i with h|h <;> simp [h]) (pow_ne_zero d (R.ne _))
  exact ⟨d, realize (fun i => R.ne (A i)) hn (twins R he A b d)
    (dense h h' hm hne) hd ⟨LinearMap.id,rfl⟩⟩

end Ngon.Six.Kernel
