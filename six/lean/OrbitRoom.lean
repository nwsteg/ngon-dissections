import SmallCentre

/-!
# Paths in the middle disk

For these small offsets we can turn through any angle while staying
inside. Two inverse blocks about different centres give a translation.
Rotating that translation gives a step in any generator direction.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate

variable {b θ u c : ℝ} {x y : ℂ}

theorem centre_pair (hb : tiny b) (hu : axis b u) :
    ‖centre u - centre b‖ ≤ 2/1000 := by
  have h := norm_delta (centre u) O (centre b)
  rw [norm_sub_rev O] at h
  linarith [centre_near hb hu, centre_near hb (.inl rfl)]

/-- A universal workspace, independent of the number of sides. -/
def hub : Set ℂ := closedBall O (798/1000)

theorem in_hub (hb : tiny b) (hx : ‖x-centre b‖ ≤ 796/1000) :
    x ∈ interior hub := by
  apply interior_maximal (show ball O (798/1000) ⊆ hub from ball_subset_closedBall) isOpen_ball
  rw [mem_ball,dist_eq_norm]
  linarith [centre_near hb (.inl rfl),norm_delta x (centre b) O]

theorem arc_bound (hb : tiny b) (hu : axis b u) (x : ℂ) (t : ℝ) :
    ‖arc (centre u) t x - centre b‖ ≤ ‖x-centre b‖ + 4/1000 := by
  have hx := norm_delta x (centre b) (centre u)
  rw [norm_sub_rev (centre b)] at hx
  refine (norm_delta _ (centre u) _).trans ?_
  rw [arc,add_sub_cancel_left,norm_mul,circle_norm,one_mul]
  linarith [centre_pair hb hu]

theorem arc_inside (hb : tiny b) (hu : axis b u)
    (hx : ‖x-centre b‖ ≤ 79/100) (t : ℝ) :
    arc (centre u) t x ∈ interior hub :=
  in_hub hb (by linarith [arc_bound hb hu x t])

theorem full_turn (hb : tiny b)
    (hx : ‖x-centre b‖ ≤ 79/100) (θ : ℝ) (j : ℤ) :
    Road b θ (interior hub) x (around b θ j x) j := by
  have pos (z : ℂ) (hz : ‖z-centre b‖ ≤ 79/100) (i : ℕ) :
      Road b θ (interior hub) z (around b θ i z) i := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,around_zero]
      exact .stay _
    | succ i ih =>
      have hw := (around_norm b θ i z).trans_le hz
      rw [Nat.cast_succ,around_add]
      rw [show around b θ 1 = arc (centre b) (3*θ) by
        funext t; rw [around,zpow_one]; rfl]
      exact ih.append (.block (.inl rfl)
        (arc_inside hb (.inl rfl) hw _) (arc_inside hb (.inl rfl) hw _))
        (in_hub hb (by linarith))
  cases j with
  | ofNat i => exact pos x hx _
  | negSucc i =>
    rw [Int.negSucc_eq,← Nat.cast_succ]
    have hp := pos _ ((around_norm b θ (-((i+1 : ℕ) : ℤ)) x).trans_le hx) (i+1)
    rw [← around_add,neg_add_cancel,around_zero] at hp
    exact hp.reverse

theorem opposed (hb : tiny b) (hu : axis b u) (hc : axis b c)
    (hx : ‖x-centre b‖ ≤ 78/100) (θ : ℝ) :
    Road b θ (interior hub) x (x + (1-E θ)*(centre u-centre c)) 0 := by
  let y := arc (centre c) (-(3*θ)) x
  have hx' : ‖x-centre b‖ ≤ 79/100 := by linarith
  have hy : ‖y-centre b‖ ≤ 79/100 := by
    dsimp only [y]
    linarith [arc_bound hb hc x (-(3*θ))]
  have ha : arc (centre u) (3*θ) y = x + (1-E θ)*(centre u-centre c) := by
    have he := unwind (centre u) (centre c) x (-(3*θ)) (3*θ)
    rw [add_neg_cancel,circle_zero,sub_self,zero_mul,zero_add] at he
    unfold y E
    linear_combination he
  rw [← ha]
  have h₁ : Road b θ (interior hub) x y (-1) :=
    .backward hc (arc_inside hb hc hx' _) (arc_inside hb hc hx' _)
  exact h₁.append (.block hu (arc_inside hb hu hy _) (arc_inside hb hu hy _))
    (in_hub hb (by linarith))

theorem step_cost (hb : tiny b) (θ : ℝ) (j : ℤ) (x : ℂ) :
    ‖x + E θ ^ j * v b θ - centre b‖ ≤ ‖x - centre b‖ + 4/1000 := by
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_zpow,E_norm,one_zpow,one_mul]
  exact add_le_add_right (v_bound hb θ) _

theorem one_step (hb : tiny b)
    (hx : ‖x-centre b‖ ≤ 78/100) (θ : ℝ) (j : ℤ) :
    Road b θ (interior hub) x (x + E θ ^ j * v b θ) 0 := by
  let y := around b θ (-j) x
  have hy : ‖y-centre b‖ ≤ 78/100 := (around_norm ..).trans_le hx
  have hz : ‖y + v b θ - centre b‖ ≤ 79/100 := by
    have h := step_cost hb θ 0 y
    rw [zpow_zero,one_mul] at h
    linarith
  have p := full_turn hb (x := x) (by linarith) θ (-j)
  have q := opposed hb (.inl rfl) (.inr rfl) hy θ
  have r := full_turn hb hz θ j
  have hp := (p.append q (in_hub hb (x := y) (by linarith))).append r
    (in_hub hb (x := y + v b θ) (by linarith))
  have he : around b θ j (y + v b θ) = x + E θ ^ j * v b θ := by
    have he' : around b θ j y = x := by
      unfold y
      rw [← around_add,neg_add_cancel,around_zero]
    unfold around at he' ⊢
    linear_combination he'
  change Road b θ _ x (around b θ j (y + v b θ)) (-j+0+j) at hp
  rwa [he,add_zero,neg_add_cancel] at hp

end Ngon.Six.Transport.Tight
