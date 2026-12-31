import Place
import RegThree.Transfer
import RegularDissection.Basic

/-!
# From RegularDissection.Dissects to an aligned finite set of views

The period condition is stated on pairs of the actual isometries.
Taking one image to be the prototype sets one translation to zero.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Kernel Set
open scoped ComplexConjugate Classical

variable {ι : Type*} {n q : ℕ}

abbrev Motion := Plane ≃ᵢ Plane

/-- Every directly related pair differs by a rotation through a multiple
of 2π/q and an arbitrary translation. Reflected relations are unrestricted. -/
def Period (f : ι → Motion) (q : ℕ) :=
  ∀ (i j : ι) (t a : ℂ), (∀ z, coords (f j z) = t + a * coords (f i z)) → a^q = 1

def converted (f : ι → Motion) (i : ι) : Iso := (coords.symm.trans (f i)).trans coords

def adjusted (f : ι → Motion) (u i : ι) : Iso :=
  (converted f u).symm.trans (converted f i)

theorem relations {f : ι → Motion} (hf : Period f q) (u i j : ι)
    (t a : ℂ) (h : ∀ z, adjusted f u j z = t + a * adjusted f u i z) : a ^ q = 1 := by
  apply hf i j t a
  intro z
  simpa only [adjusted, converted, IsometryEquiv.trans_apply, IsometryEquiv.symm_trans_apply,
    IsometryEquiv.symm_symm, IsometryEquiv.symm_apply_apply] using h (coords (f u z))

theorem equal_powers {f : ι → Motion} (hf : Period f q) (u : ι)
    {x : ι → Circle} {s : ι → Bool}
    (h : ∀ i z, adjusted f u i z = adjusted f u i 0 +
      (x i : ℂ) * (if s i then conj z else z))
    (i j : ι) (he : s i = s j) : (x j : ℂ)^q = (x i : ℂ)^q := by
  let a := (x j : ℂ) / (x i : ℂ)
  have ha : a * (x i : ℂ) = (x j : ℂ) := div_mul_cancel₀ _ (Circle.coe_ne_zero _)
  have hh : a^q = 1 := by
    apply relations hf u i j (adjusted f u j 0 - a * adjusted f u i 0)
    intro z
    rw [h j z, h i z, he, mul_add a, ← mul_assoc a, ha]
    ring
  rw [← ha, mul_pow, hh, one_mul]

theorem choose_axis (n q : ℕ) (hq : 0 < q) {x : ι → Circle} {s : ι → Bool}
    (h : ∀ i j, s i = s j → (x j : ℂ)^q = (x i : ℂ)^q) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ aligned q n c ∧ ∀ i, s i = true → (x i : ℂ)^q = c^q := by
  by_cases hs : ∃ i, s i = true
  · obtain ⟨u,hu⟩ := hs
    obtain ⟨a,ha⟩ := align q n (x u)
    refine ⟨_, ?_, ha, ?_⟩
    · have hn : ‖spin q a‖ = 1 := (rotations hq).norm a
      rw [norm_mul, hn, Circle.norm_coe, one_mul]
    · intro i hi
      rw [mul_pow, spin_pow, one_mul]
      exact h u i (hu.trans hi.symm)
  · exact ⟨1,norm_one,.inl (one_pow _),fun i hi => (hs ⟨i,hi⟩).elim⟩

theorem direct_power {f : ι → Motion} (hf : Period f q) (u i : ι) (x : Circle)
    (h : ∀ z, adjusted f u i z = adjusted f u i 0 + (x:ℂ) * z) :
    (x:ℂ)^q = 1 := by
  apply relations hf u u i (adjusted f u i 0)
  intro z
  have hu : adjusted f u u z = z := (converted f u).apply_symm_apply _
  rw [hu, h z]

theorem representation {f : ι → Motion} (hf : Period f q) (n : ℕ) (hq : 0 < q) (u : ι) :
    ∃ (c : ℂ) (D : Plan (Spin q) ι), ‖c‖ = 1 ∧ aligned q n c ∧
      (∃ i, D.b i = 0) ∧ ∀ i, ⇑(adjusted f u i) = place (rotations hq) c D i := by
  choose x s h using fun i => iso_form (adjusted f u i)
  obtain ⟨c,hc,ha,hx⟩ := choose_axis n q hq (equal_powers hf u h)
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  have hy (i : ι) : ∃ a : Spin q, spin q a = firstFlip c (s i) (x i) := by
    cases hi : s i
    · exact spin_onto (Circle.coe_ne_zero _) (direct_power hf u i _
        (by simpa [hi] using h i))
    · have hg : conj (x i : ℂ) = (x i : ℂ)⁻¹ := (Complex.inv_eq_conj (Circle.norm_coe _)).symm
      change ∃ a : Spin q, spin q a = c * conj (x i : ℂ)
      rw [hg]
      apply spin_onto (mul_ne_zero hn (inv_ne_zero (Circle.coe_ne_zero _)))
      rw [mul_pow, inv_pow, hx i hi, mul_inv_cancel₀ (pow_ne_zero _ hn)]
  choose A hA using hy
  let D : Plan (Spin q) ι := ⟨s,A,fun i => firstFlip c (s i) (adjusted f u i 0)⟩
  refine ⟨c,D,hc,ha,⟨u,?_⟩,?_⟩
  · have hu : adjusted f u u 0 = 0 := (converted f u).apply_symm_apply _
    simp [D, hu, firstFlip]
  intro i
  funext z
  rw [h i z]
  change _ = firstFlip c (s i) (firstFlip c (s i) (adjusted f u i 0) + spin q (A i) * z)
  rw [hA]
  cases hi : s i
  · rfl
  · simp [firstFlip, ← Complex.inv_eq_conj hc]
    field_simp

theorem transfer {P : Set Plane} {f : ι → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f) (hn : 0 < n) (u : ι) :
    ∃ Q : Set ℂ, Region Q ∧ (interior (frame n 1)).Nonempty ∧
      Tiling (frame n 1) (fun i => adjusted f u i '' Q) := by
  have hp : RegThree.Polygonal P := h.1
  obtain ⟨hr,ht⟩ := hp.transfer
  let Q := converted f u '' (coords '' P)
  have hQ : Region Q := hr.image _
  have he (i : ι) : adjusted f u i '' Q = coords '' (f i '' P) := by
    simp [Q, adjusted, image_image, converted]
  have hw : (⋃ i, adjusted f u i '' Q) = frame n 1 := by
    simp_rw [he]
    rw [← image_iUnion, h.2.1]
    exact coords_polygon hn
  refine ⟨Q,hQ,?_, fun i => hQ.image _,hw,?_⟩
  · have hi : (interior (adjusted f u u '' Q)).Nonempty := by
      rw [← iso_int]
      apply Nonempty.image
      unfold Q
      rw [← iso_int]
      exact ht.image _
    exact hi.mono (interior_mono (hw ▸ subset_iUnion (fun i => adjusted f u i '' Q) u))
  · intro i j hij
    rw [he, he, ← iso_int coords, ← iso_int coords, disjoint_image_iff coords.injective]
    exact h.2.2 hij

end Ngon.Six.Views
