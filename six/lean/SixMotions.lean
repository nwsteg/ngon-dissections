import WeightedLower

/-!
# The actual rotation period of the six motions
-/
noncomputable section
namespace Ngon.Six.Views
open Set RegThree Complex
open Transport (arc centre circle ink angle SignedSix)
open scoped ComplexConjugate

abbrev Slots := Bool × Fin 3

def revolve (a : ℂ) (t : ℝ) : Iso where
  toFun := arc a t
  invFun := arc a (-t)
  left_inv := Transport.arc_back a t
  right_inv := fun z => Transport.arc_cancel a z t
  isometry_toFun := Isometry.of_dist_eq (by
    intro x y
    change dist (arc a t x) (arc a t y) = dist x y
    rw [dist_eq_norm,dist_eq_norm,show arc a t x - arc a t y = circle t * (x-y) by
      unfold arc; ring,norm_mul,Transport.circle_norm,one_mul])

def mirror (s : Bool) : Iso :=
  if s then conjLIE.toIsometryEquiv else IsometryEquiv.refl ℂ

def motions (b θ : ℝ) (i : Slots) : Iso :=
  (revolve (centre b) (i.2.val * θ)).trans (mirror i.1)

theorem motion_at (b θ : ℝ) (s : Bool) (i : Fin 3) (z : ℂ) :
    motions b θ (s,i) z =
    if s then conj (arc (centre b) (i.val*θ) z) else arc (centre b) (i.val*θ) z := by
  cases s <;> rfl

theorem inverse_at (b θ : ℝ) (s : Bool) (i : Fin 3) (z : ℂ) :
    (motions b θ (s,i)).symm z =
      arc (centre b) (-(i.val*θ)) (if s then conj z else z) := by
  cases s <;> rfl

theorem motion_sum (b θ : ℝ) (z : ℂ) (f : ℂ → ℤ) :
    ∑ i, f ((motions b θ i).symm z) = Transport.six b θ f z := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp [Fin.sum_univ_three,inverse_at,Transport.arc_zero,Transport.six,Transport.three]

theorem placed {n : ℕ} {b θ : ℝ} (h : SignedSix n b θ) :
    ∃ f, SignedCount n (motions b θ) f := by
  obtain ⟨f,hf,hc,he⟩ := h
  refine ⟨f,hf,?_,he.mono fun z hz => (motion_sum ..).trans hz⟩
  rintro z hz ⟨s,i⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hc z hz
  rw [motion_at]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl <;> cases s <;>
    simp [Transport.arc_zero,h₀,h₁,h₂,h₃,h₄,h₅]

theorem unit_difference (b : ℝ) {q : ℕ} (hq : 0 < q) (i : Slots) :
    (motions b (angle q) i 1 - motions b (angle q) i 0)^q = 1 := by
  obtain ⟨s,j⟩ := i
  have he : arc (centre b) (j.val * angle q) 1 - arc (centre b) (j.val * angle q) 0 =
      OddFour.root q ^ j.val := by
    rw [OddFour.root_pow]
    have h₁ : circle (j.val * angle q) = exp ((2 * Real.pi * j.val / q : ℝ) * (I : ℂ)) := by
      rw [circle,angle,show (j.val:ℝ) * (2*Real.pi/q) = 2 * Real.pi * j.val / q by ring]
    rw [arc,arc,h₁]
    ring
  have hh : (OddFour.root q ^ j.val)^q = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,(Transport.primitive hq).pow_eq_one,one_pow]
  cases s
  · rw [motion_at,motion_at]
    simp only [Bool.false_eq_true,ite_false,he,hh]
  · rw [motion_at,motion_at]
    simp only [ite_true,← map_sub,he,← map_pow,hh,map_one]

theorem period_of_motions (b : ℝ) {q : ℕ} (hq : 0 < q) : Common (motions b (angle q)) q := by
  intro i j t a h
  have he := unit_difference b hq j
  rw [h,h,add_sub_add_left_eq_sub,← mul_sub,mul_pow,unit_difference b hq,mul_one] at he
  exact he

theorem least_period (b : ℝ) {q k : ℕ} (hq : 0 < q)
    (h : Common (motions b (angle q)) k) : q ∣ k := by
  apply (Transport.primitive hq).dvd_of_pow_eq_one
  apply h (false,0) (false,1) (centre b - OddFour.root q * centre b)
  intro z
  simp [motion_at,Transport.root_circle,Transport.arc_zero]
  unfold arc
  ring

end Ngon.Six.Views
