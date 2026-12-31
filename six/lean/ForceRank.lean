import DihedralViews
import ReadMass
import RankSpace

/-!
# A rank bound from any solution of the endpoint equations

The input is a family of mass equations for the regular polygon.
No pairing of its placements is required.
-/

noncomputable section
namespace Ngon.Six.Views
open RegThree Finset Kernel Module
open scoped ComplexConjugate Classical

variable {G I : Type*} [CommGroup G] {K : Subfield ℂ}
variable (R : Rot K G) (c : ℂ) (D : Plan G I)

theorem flip_twice (hc : ‖c‖ = 1) (s : Bool) (x : ℂ) :
    firstFlip c s (firstFlip c s x) = x := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  cases s
  · rfl
  · simp only [firstFlip, ite_true, map_mul, starRingEnd_apply, star_star]
    rw [← starRingEnd_apply, ← Complex.inv_eq_conj hc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem other_flip (s : Bool) (x : ℂ) :
    firstFlip c (!s) (firstFlip c s x) = c * conj x := by
  cases s <;> rfl

/-- Pick coordinates in which the common reflection becomes conjugation. -/
theorem normalize (hc : ‖c‖ = 1) : ∃ d : ℂ, d ≠ 0 ∧ d * c = conj d := by
  by_cases h : c = -1
  · exact ⟨Complex.I, Complex.I_ne_zero, by simp [h]⟩
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  refine ⟨1 + conj c, fun he => h ?_, ?_⟩
  · have hh := congrArg (starRingEnd ℂ) he
    simp at hh
    exact eq_neg_of_add_eq_zero_right hh
  · rw [map_add, map_one, starRingEnd_apply, starRingEnd_apply, star_star, add_mul, one_mul,
      ← starRingEnd_apply, ← Complex.inv_eq_conj hc, inv_mul_cancel₀ hn, add_comm]

def direction (s : Bool) (a : G) := if s then a⁻¹ else a

def sign (s : Bool) : ℂ := if s then -1 else 1

variable [Fintype G] [Fintype I] {R c D}
variable {u : G → Mass}

theorem column_test (hc : ‖c‖ = 1)
    (hu : Null (moves R c D) (fun y => if y.1 then -u y.2 else u y.2))
    (s : Bool) (x : G) (f : ℂ → ℂ) :
    ∑ i, sign (D.rev i) * readAt (fun t =>
      f (t + R.val (x * (direction s (D.A i))⁻¹) * firstFlip c s (D.b i)))
        (u (x * (direction s (D.A i))⁻¹)) = 0 := by
  have hh := congrArg (readAt f) (hu.column (s,x))
  rw [map_sum, map_zero] at hh
  apply mul_left_cancel₀ (a := sign s) (by cases s <;> norm_num [sign])
  rw [mul_zero, ← hh, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [read_shift]
  cases s
  · change _ = readAt (fun t => f (t + R.val (x * (D.A i)⁻¹) *
        firstFlip c (D.rev i) (firstFlip c (D.rev i) (D.b i))))
      (if D.rev i then -u (x * (D.A i)⁻¹) else u (x * (D.A i)⁻¹))
    rw [flip_twice c hc]
    cases h : D.rev i <;> simp [sign, direction, firstFlip]
  · change _ = readAt (fun t => f (t + R.val (x * D.A i) *
        firstFlip c (!(D.rev i)) (firstFlip c (D.rev i) (D.b i))))
      (if !(D.rev i) then -u (x * D.A i) else u (x * D.A i))
    rw [other_flip c]
    cases h : D.rev i <;> simp [sign, direction, firstFlip]

def support (v : G → Mass) := univ.biUnion (fun z => (v z).coeff.support)
def coef (v : G → Mass) (z : G) (j : support v) : ℂ := (v z).coeff j
def points (v : G → Mass) (d : ℂ) (j : support v) : ℂ := d * j.val
def offsets (D : Plan G I) (d : ℂ) (i : I) := d * D.b i

omit [CommGroup G] in
theorem live (hu : u ≠ 0) : ∃ z j, coef u z j ≠ 0 := by
  by_contra! h
  apply hu
  funext z
  apply AddMonoidAlgebra.coeff_injective
  ext a
  simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, zero_apply]
  by_contra he
  have ha : a ∈ support u := mem_biUnion.mpr ⟨z, mem_univ _, Finsupp.mem_support_iff.mpr he⟩
  have hh := h z ⟨a,ha⟩
  exact he (by exact_mod_cast (show ((u z).coeff a : ℂ) = 0 from hh))

theorem kernel_pair (hc : ‖c‖ = 1)
    (hu : Null (moves R c D) (fun y => if y.1 then -u y.2 else u y.2))
    {d : ℂ} (hd : d * c = conj d) (s : Bool) :
    Kills R (fun i => direction s (D.A i)) (fun i => sign (D.rev i))
      (fun i => if s then conj (offsets D d i) else offsets D d i)
      (points u d) (coef u) := by
  intro x f
  rw [← column_test hc hu s x (fun z => f (d * z))]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have hs (z : G) : (u z).coeff.support ⊆ support u :=
    fun _ ha => mem_biUnion.mpr ⟨z,mem_univ _,ha⟩
  rw [read_points _ _ (support u) (hs _)]
  refine sum_congr rfl fun j _ => ?_
  have he : d * firstFlip c s (D.b i) =
      (if s then conj (offsets D d i) else offsets D d i) := by
    cases s
    · rfl
    · simp only [firstFlip, offsets, ite_true, map_mul, ← hd, mul_assoc]
  simp only [coef, points, mul_add, mul_left_comm d (R.val _), he]

theorem force [Countable K] {s : Bool} {r : ℂ} {B : Bool × G → Mass}
    (he : Solves (moves R c D) r (target s) B)
    (hc : ‖c‖ = 1) (hr : minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0))
    (hk : 3 ≤ Fintype.card I) (hb : ∃ i, D.b i = 0) :
    s = true ∧ ∃ d : ℂ, d ≠ 0 ∧ d * c = conj d ∧
      finrank K (translations K (offsets D d)) < Fintype.card I := by
  obtain ⟨hs,u,hne,hu⟩ := paired he hc hr hk
  obtain ⟨d,hd,hc'⟩ := normalize c hc
  refine ⟨hs,d,hd,hc',rank_bound (R := R) (A := D.A) (e := fun i => sign (D.rev i))
    (p := points u d) ?_ (live hne) ?_ ?_ (kernel_pair hc hu hc' false) (kernel_pair hc hu hc' true)⟩
  · exact fun _ _ h => Subtype.ext (mul_left_cancel₀ hd h)
  · intro i
    cases h : D.rev i <;> simp [sign]
  · obtain ⟨i,hi⟩ := hb
    exact ⟨i, by simp [offsets, hi]⟩

end Ngon.Six.Views
