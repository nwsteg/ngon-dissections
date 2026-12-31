import OrbitRoom

/-!
# Every generated motion in the core has a route with internal clearance
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate

variable {b θ : ℝ} {x y : ℂ} {m : ℤ}

theorem short_step (hb : tiny b) (hx : ‖x-centre b‖ ≤ 70/100)
    (θ : ℝ) (j : ℤ) (hm : -1 ≤ m ∧ m ≤ 1) :
    Road b θ (interior hub) x (x + m • (E θ ^ j * v b θ)) 0 := by
  rcases show m = 0 ∨ m = 1 ∨ m = -1 by omega with rfl|rfl|rfl
  · rw [zero_smul,add_zero]; exact .stay _
  · rw [one_smul]; exact one_step hb (by linarith) θ j
  · rw [neg_smul,one_smul]
    apply Road.undo
    let z := x + -(E θ ^ j * v b θ)
    have hz : ‖z-centre b‖ ≤ 78/100 := by
      unfold z
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg,norm_mul,norm_zpow,E_norm,one_zpow,one_mul]
      linarith [v_bound hb θ]
    simpa [z] using one_step hb hz θ j

theorem two_steps (hb : tiny b) (hx : ‖x-centre b‖ ≤ 70/100)
    (hy : ‖y-centre b‖ ≤ 70/100) {i j : ℤ} (hi : -1 ≤ i ∧ i ≤ 1)
    (hj : -1 ≤ j ∧ j ≤ 1) (he : y = x + (i • v b θ + j • w b θ)) :
    Road b θ (interior hub) x y 0 := by
  have hv : ‖i • v b θ‖ ≤ 4/1000 := by
    rcases show i = 0 ∨ i = 1 ∨ i = -1 by omega with rfl|rfl|rfl <;>
      simp [v_bound hb θ]
    norm_num
  have hz : x + i • v b θ ∈ interior hub := by
    apply in_hub hb
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  have hp := short_step hb hx θ 0 hi
  rw [zpow_zero,one_mul] at hp
  have hq := short_step hb hy θ (-1) (m := -j) (by omega)
  rw [zpow_neg,zpow_one,inv_eq_conj (E_norm θ),← w,
    show y + -j • w b θ = x + i • v b θ by rw [he,neg_smul]; abel] at hq
  exact hp.translated hq.undo hz

theorem walk (hb : tiny b)
    (hx : ‖x-centre b‖ ≤ 65/100) (hy : ‖y-centre b‖ ≤ 65/100)
    (ht : y-x ∈ grid b θ) : Road b θ (interior hub) x y 0 := by
  refine grid_walk (fun z => ‖z - centre b‖ ≤ 70/100)
    (v_bound hb θ) (w_bound hb θ) ?_ ?_ (fun _ _ => two_steps hb) ht
  · intro z hz
    exact in_hub hb (by linarith)
  intro t z ht₀ ht₁ hz
  have hp : ‖(1-t) • x + t • y - centre b‖ ≤ 65/100 := by
    rw [← dist_eq_norm, ← mem_closedBall]
    exact convex_closedBall _ _ (by rwa [mem_closedBall,dist_eq_norm])
      (by rwa [mem_closedBall,dist_eq_norm]) (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel _ _)
  exact (norm_delta z ((1-t) • x + t • y) (centre b)).trans (by linarith)

theorem sum_path (h : Turns b θ) {t : ℂ}
    (ht : Shift b θ t) (hx : ‖x-centre b‖ ≤ 61/100) (hy : ‖y-centre b‖ ≤ 61/100)
    (he : y-x-t ∈ grid b θ) : Road b θ (interior hub) x y 0 := by
  induction ht generalizing x y with
  | zero =>
    rw [sub_zero] at he
    exact walk h.small (by linarith) (by linarith) he
  | one j =>
    have hz := step_cost h.small θ j x
    rw [← sub_add_eq_sub_sub] at he
    exact (one_step h.small (x := x) (by linarith) θ j).translated
      (walk h.small (by linarith) (by linarith) he)
      (in_hub h.small (by linarith))
  | @add t u _ _ ih ig =>
    obtain ⟨z,hz,hz'⟩ := h.rounded (x+t)
    have he₁ : z-x-t ∈ grid b θ := by rwa [← sub_add_eq_sub_sub]
    have he₂ : y-z-u ∈ grid b θ := by
      rw [show y-z-u = (y-x-(t+u)) - (z-x-t) by abel]
      exact (grid b θ).sub_mem he he₁
    have hz'' : ‖z-centre b‖ ≤ 61/100 := by linarith
    exact (ih hx hz'' he₁).translated (ig hz'' hy he₂) (in_hub h.small (by linarith))
  | @neg t _ ih =>
    have he' : x-y-t ∈ grid b θ := by
      rw [show x-y-t = -(y-x- -t) by abel]
      exact (grid b θ).neg_mem he
    exact (ih hy hx he').undo

theorem core_paths (h : Turns b θ)
    (hx : ‖x-O‖ ≤ 6/10) (hy : ‖y-O‖ ≤ 6/10) {j : ℤ}
    (he : Related b θ x y j) : Road b θ (interior hub) x y j := by
  have hp : ‖O - centre b‖ ≤ 1/1000 := by
    rw [norm_sub_rev]; exact centre_near h.small (.inl rfl)
  have hx' : ‖x-centre b‖ ≤ 61/100 := (norm_delta x O _).trans (by linarith)
  have hy' : ‖y-centre b‖ ≤ 61/100 := (norm_delta y O _).trans (by linarith)
  have hz := (around_norm b θ j x).trans_le hx'
  have hw := sum_path h he hz hy' (by rw [sub_self]; exact (grid b θ).zero_mem)
  simpa only [add_zero] using (full_turn h.small (x := x) (by linarith) θ j).append hw
    (in_hub h.small (by linarith))

end Ngon.Six.Transport.Tight
