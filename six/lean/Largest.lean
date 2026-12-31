import Amplify

/-!
# The largest entry argument

Pair the summands in each column. The distinguished pair contributes
one exponentially weighted expression. Each other pair contributes zero
or a signed copy of an unweighted expression. Comparing the two lists
forces the latter to vanish, then the entire vector to vanish.
-/

noncomputable section
namespace Ngon.Six.Kernel
open scoped ComplexConjugate
open Module Finset

variable {G I : Type*} {K : Subfield ℂ} [CommGroup G] {R : Rot K G}

/-- A coarse estimate suffices. Both marked indices give the same value. -/
theorem remainder [Fintype I] {f : I → ℂ} {v : ℂ} {i j : I}
    (hne : j ≠ i) (hi : f i = v) (hj : f j = v) (hf : ∑ k, f k = 0)
    {M : ℝ} (hm : 0 ≤ M) (h : ∀ k, k ≠ i → k ≠ j → ‖f k‖ ≤ M) :
    ‖v‖ ≤ (Fintype.card I : ℝ) * M := by
  classical
  let g (k : I) : ℂ := (if k = i then v else 0) + (if k = j then v else 0) - f k
  have hg : (∑ k, g k) = 2 * v := by simp [g, sum_sub_distrib, sum_add_distrib, hf, two_mul]
  have hu (k : I) (_ : k ∈ univ) : ‖g k‖ ≤ M := by
    by_cases h₁ : k = i
    · subst k
      simpa [g, hi, hne.symm] using hm
    by_cases h₂ : k = j
    · subst k
      simpa [g, hj, hne] using hm
    simpa [g, h₁, h₂] using h k h₁ h₂
  have hle := norm_sum_le_of_le univ (f := g) (n := fun _ => M) hu
  rw [hg, norm_mul] at hle
  norm_num at hle
  linarith [norm_nonneg v]

def plain (t : G) (s : ℂ) (y : G → ℂ) (z : G) := y z + s * y (z * t)

def marked (R : Rot K G) (t : G) (s a : ℂ) (y : G → ℂ) (z : G) :=
  expo (R.val z * a) * y z + s * (expo (-(R.val z * a)) * y (z * t))

variable {A : I → G} {e : I → ℂ} {F : I → I} {i : I} {t : G} {s : ℂ} {y : G → ℂ}

omit [CommGroup G] in
theorem twice [Fintype I] (h : Function.Involutive F)
    {f : I → ℂ} (hf : ∑ j, f j = 0) :
    ∑ j, (f j + f (F j)) = 0 := by
  have h₀ : ∑ i, f (F i) = ∑ i, f i := Equiv.sum_comp (Function.Involutive.toPerm F h) f
  rw [sum_add_distrib, h₀, hf, add_zero]

theorem Sides.index (h : Sides R A e F i t s) (z : G) :
    z * A i * (A (F i))⁻¹ = z * t := by
  rw [h.start.1, mul_inv, h.inv, ← mul_assoc, mul_inv_cancel_right]

theorem estimate [Fintype I] [DecidableEq I]
    (h : Sides R A e F i t s) {a : ℂ} (hy : Null R A e (selected F i a) y)
    (z : G) {M : ℝ} (hm : 0 ≤ M) (hu : ∀ x, ‖plain t s y x‖ ≤ M) :
    ‖marked R t s a y z‖ ≤ (Fintype.card I : ℝ) * M := by
  let row (j : I) := z * A i * (A j)⁻¹
  let f (j : I) := e j * (expo (R.val (row j) * selected F i a j) * y (row j))
  have hf : ∑ j, f j = 0 := hy (z * A i)
  have hi : f i + f (F i) = e i * marked R t s a y z := by
    have hr : row (F i) = z * t := h.index z
    have hr' : row i = z := mul_inv_cancel_right _ _
    simp only [f, hr, hr', h.start.2, selected, true_or, or_true, ite_true]
    rw [map_mul, h.neg, mul_neg, mul_one, neg_mul, marked]
    ring
  have hj : f (F i) + f (F (F i)) = e i * marked R t s a y z := by
    rw [h.invol i, add_comm, hi]
  rw [← one_mul ‖marked R t s a y z‖, ← h.sign i, ← norm_mul]
  refine remainder (h.free i) hi hj (twice h.invol hf) hm ?_
  intro j h₁ h₂
  have h₃ : F j ≠ i := by
    intro hj'
    apply h₂
    rw [← hj', h.invol j]
  have h₄ : F j ≠ F i := h.invol.injective.ne h₁
  simp only [f, selected, h₁, h₂, h₃, h₄, or_self, ite_false, mul_zero, expo_zero, one_mul]
  rcases h.move j with ⟨ha,hs⟩|⟨ha,hs⟩
  · have he : row (F j) = row j := by dsimp only [row]; rw [ha]
    rw [he, hs, neg_mul, add_neg_cancel, norm_zero]
    exact hm
  · have he : row (F j) = row j * t := by
      dsimp only [row]; rw [ha, mul_inv, h.inv]; simp only [mul_assoc]
    rw [he, hs, mul_assoc, ← mul_add, norm_mul, h.sign, one_mul]
    exact hu _

theorem expanded_sum (z : G) (a : ℂ) (R : Rot K G) (t : G) (s : ℂ) (y : G → ℂ) :
    marked R t s a y z + marked R t s (-a) y z =
      (expo (R.val z * a) + expo (-(R.val z * a))) * plain t s y z := by
  simp only [marked, plain, mul_neg, neg_neg]
  ring

variable [Fintype G] [Fintype I]

/-- A sufficiently large specialization precludes a common nonzero vector. -/
theorem zero [DecidableEq I]
    (h : Sides R A e F i t s) {a : ℂ}
    (ha : ∀ z : G, expo (R.val z * a) ≠ expo (-(R.val z * a)) ∧
      2 * (Fintype.card I : ℝ) < ‖expo (R.val z * a) + expo (-(R.val z * a))‖)
    (hy : Null R A e (selected F i a) y)
    (hy' : Null R (fun j => (A j)⁻¹) e (selected F i (-a)) y) :
    y = 0 := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun z => ‖plain t s y z‖) univ_nonempty
  let M := ‖plain t s y x‖
  have hm : 0 ≤ M := norm_nonneg _
  have hu (z) : ‖plain t s y z‖ ≤ M := hx z (mem_univ _)
  have bound (z : G) := estimate h hy z hm hu
  have bound' (z : G) := estimate h.reverse hy' z hm hu
  have hn : M = 0 := by
    by_contra hn
    have hh := lt_of_le_of_ne hm (Ne.symm hn)
    have hlo := mul_lt_mul_of_pos_right (ha x).2 hh
    have he := expanded_sum x a R t s y
    have hhi := (norm_add_le _ _).trans (add_le_add (bound x) (bound' x))
    rw [he, norm_mul] at hhi
    change _ * M ≤ _ at hhi
    linarith
  funext z
  have hu₀ : plain t s y z = 0 := norm_le_zero_iff.mp (by simpa only [hn] using hu z)
  have hv₀ : marked R t s a y z = 0 :=
    norm_le_zero_iff.mp (by simpa only [hn, mul_zero] using bound z)
  change y z = 0
  apply (mul_eq_zero.mp (show
    (expo (R.val z * a) - expo (-(R.val z * a))) * y z = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (ha z).1)
  unfold plain at hu₀
  unfold marked at hv₀
  linear_combination hv₀ - expo (-(R.val z * a)) * hu₀

/-- The common-kernel rank bound before using the two extra dimensions from
shifting the prototype origin. The left side is the dimension of all
simultaneous substitutions of the translations and their conjugates. -/
theorem dimension {J : Type*} [Fintype J] {p : J → ℂ} {w : G → J → ℂ}
    {b : I → ℂ} (hp : Function.Injective p) (hw : ∃ z j, w z j ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (h : Kills R A e b p w)
    (h' : Kills R (fun j => (A j)⁻¹) e (fun j => conj (b j)) p w) :
    finrank ℂ (coords K b).range ≤ Fintype.card I + 1 := by
  classical
  by_contra! hd
  have hd' : Fintype.card I + 2 ≤ finrank ℂ (coords K b).range := by omega
  obtain ⟨d,F,v,hp'⟩ := force hp hw he h h' hd'
  obtain ⟨i,t,s,hs⟩ := sides he hp'
  obtain ⟨a,ha⟩ := amplifier R (2 * (Fintype.card I : ℝ)) (by positivity)
  obtain ⟨f,hf⟩ := single_pair hp' hd' i a
  obtain ⟨y,⟨z,hz⟩,hy,hy'⟩ := both h h' hp hw v f
  have heq : (fun j => f (recenter R A b v j)) = selected F i a :=
    funext fun j => (hf j).1
  have heq' : (fun j => f (conj (recenter R A b v j))) = selected F i (-a) := by
    ext j
    rw [(hf j).2]
    unfold selected
    split <;> simp
  rw [heq] at hy
  rw [heq'] at hy'
  exact hz (congrFun (zero hs ha hy hy') z)

end Ngon.Six.Kernel
