import GridRoute

/-!
# Moving near a rotation centre

In a small ball around the upper centre, arbitrary turns cost no
extra clearance. Fold intermediate sums back to this ball by the
two-dimensional grid.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P : Set ℂ} {b θ : ℝ} {x y : ℂ}

theorem around_norm (b θ : ℝ) (j : ℤ) (x : ℂ) :
    ‖around b θ j x - centre b‖ = ‖x - centre b‖ := by
  rw [around,add_sub_cancel_left,norm_mul,norm_zpow,E_norm,one_zpow,one_mul]

theorem near_room (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : ‖x-centre b‖ ≤ 2*stride θ) : Room P (2*stride θ) x :=
  (H.centre hb (.inl rfl)).nudge (by linarith [h.bound,h.width])

theorem near_inside (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : ‖x-centre b‖ ≤ 2*stride θ) : x ∈ interior P :=
  (near_room H hb h hx).inside (by linarith [h.width])

theorem around_road (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : ‖x-centre b‖ ≤ 2*stride θ) (j : ℤ) :
    Road b θ (interior P) x (around b θ j x) j := by
  have pos (z : ℂ) (hz : ‖z-centre b‖ ≤ 2*stride θ) (i : ℕ) :
      Road b θ (interior P) z (around b θ i z) i := by
    induction i with
    | zero =>
      rw [Nat.cast_zero, around_zero]
      exact .stay _
    | succ i ih =>
      have hw := (around_norm b θ i z).trans_le hz
      have hp := short_up H hb h (.inl rfl)
        ((near_room H hb h hw).mono (by linarith [h.width]))
      rw [Nat.cast_succ,around_add]
      rw [show around b θ 1 = arc (centre b) (3*θ) by
        funext t; rw [around,zpow_one]; rfl]
      exact ih.append hp (near_inside H hb h hw)
  cases j with
  | ofNat i => exact pos x hx _
  | negSucc i =>
    rw [Int.negSucc_eq,← Nat.cast_succ]
    have hp := pos _ ((around_norm b θ (-((i+1 : ℕ) : ℤ)) x).trans_le hx) (i+1)
    rw [← around_add, neg_add_cancel,around_zero] at hp
    exact hp.reverse

theorem near_step (hb : Allowed b) (h : Small θ)
    (hx : ‖x-centre b‖ ≤ stride θ) (j : ℤ) :
    ‖x + E θ ^ j * v b θ - centre b‖ ≤ 2*stride θ := by
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_zpow,E_norm,one_zpow,one_mul]
  linarith [v_small hb h]

theorem hub_step (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : ‖x-centre b‖ ≤ stride θ) (j : ℤ) :
    Road b θ (interior P) x (x + E θ ^ j * v b θ) 0 := by
  let y := around b θ (-j) x
  have hr := h.width
  have hy : ‖y-centre b‖ ≤ stride θ := (around_norm ..).trans_le hx
  have hz : ‖y + v b θ - centre b‖ ≤ 2*stride θ := by simpa using near_step hb h hy 0
  have hy' : ‖y-centre b‖ ≤ 2*stride θ := by linarith
  have p := around_road H hb h (show ‖x-centre b‖ ≤ 2*stride θ by linarith) (-j)
  have q := step_v H hb h ((near_room H hb h hy').mono (by linarith))
  have r := around_road H hb h hz j
  have hp := (p.append q (near_inside H hb h hy')).append r (near_inside H hb h hz)
  have he : around b θ j (y + v b θ) = x + E θ ^ j * v b θ := by
    have he' : around b θ j y = x := by
      unfold y
      rw [← around_add,neg_add_cancel,around_zero]
    unfold around at he' ⊢
    linear_combination he'
  rwa [he,add_zero,neg_add_cancel] at hp

theorem rounded (hb : Allowed b) (h : Small θ) (x : ℂ) :
    ∃ y, ‖y-centre b‖ ≤ stride θ ∧ y-x ∈ grid b θ := by
  obtain ⟨s,hs,hs'⟩ := round_grid hb h (centre b - x)
  exact ⟨x+s,by rwa [show x+s-centre b = s-(centre b-x) by abel],by simpa using hs⟩

theorem hub_shift (H : Region P) (hb : Allowed b) (h : Small θ) {t : ℂ}
    (ht : Shift b θ t) (hx : ‖x-centre b‖ ≤ stride θ)
    (hy : ‖y-centre b‖ ≤ stride θ) (he : y-x-t ∈ grid b θ) :
    Road b θ (interior P) x y 0 := by
  have hr := h.width
  induction ht generalizing x y with
  | zero =>
    rw [sub_zero] at he
    exact grid_route H hb h (near_room H hb h (by linarith))
      (near_room H hb h (by linarith)) he
  | one j =>
    have hz := near_step hb h hx j
    have hz' := near_room H hb h hz
    rw [← sub_add_eq_sub_sub] at he
    exact (hub_step H hb h hx j).translated
      (grid_route H hb h hz' (near_room H hb h (by linarith)) he) (hz'.inside (by linarith))
  | @add t u _ _ ih ig =>
    obtain ⟨z,hz,hz'⟩ := rounded hb h (x+t)
    have he₁ : z-x-t ∈ grid b θ := by rwa [← sub_add_eq_sub_sub]
    have he₂ : y-z-u ∈ grid b θ := by
      rw [show y-z-u = (y-x-(t+u)) - (z-x-t) by abel]
      exact (grid b θ).sub_mem he he₁
    exact (ih hx hz he₁).translated (ig hz hy he₂) (near_inside H hb h (by linarith))
  | @neg t _ ih =>
    have he' : x-y-t ∈ grid b θ := by
      rw [show x-y-t = -(y-x- -t) by abel]
      exact (grid b θ).neg_mem he
    exact (ih hy hx he').undo

end Ngon.Six.Transport
