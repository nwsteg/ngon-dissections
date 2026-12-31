import ShortSteps

/-!
# Following a segment by short grid steps
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P : Set ℂ} {b θ : ℝ} {x y : ℂ}

theorem grid_step (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P (stride θ) x) (hy : Room P (stride θ) y)
    {m n : ℤ} (hm : -1 ≤ m ∧ m ≤ 1) (hn : -1 ≤ n ∧ n ≤ 1)
    (he : y = x + (m • v b θ + n • w b θ)) :
    Road b θ (interior P) x y 0 := by
  have hv : ‖m • v b θ‖ < stride θ := by
    rcases show m = 0 ∨ m = 1 ∨ m = -1 by omega with rfl|rfl|rfl <;>
      simp [v_strict hb h, h.width]
  have hz : x + m • v b θ ∈ interior P := hx.nearby (by rwa [add_sub_cancel_left])
  have hq := step_n H hb h hy (m := -n) (by omega)
  rw [show y + -n • w b θ = x + m • v b θ by rw [he,neg_smul]; abel] at hq
  exact (step_m H hb h hx hm).translated hq.undo hz

private theorem consecutive {N : ℕ} (hN : 0 < N) (i : ℕ) {m : ℤ} (hm : m.natAbs ≤ N) :
    let k := round (((i+1 : ℕ) : ℝ) / N * m) - round ((i : ℝ) / N * m);
    -1 ≤ k ∧ k ≤ 1 := by
  let a := (i : ℝ)/N * m
  let d := (m : ℝ)/N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : -(N : ℝ) ≤ m := by exact_mod_cast (show -(N : ℤ) ≤ m by omega)
  have h₂ : (m : ℝ) ≤ N := by exact_mod_cast (show m ≤ (N : ℤ) by omega)
  have h₃ : -1 ≤ d := (le_div_iff₀ hn).mpr (by linarith)
  have h₄ : d ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
  have heq : (((i+1 : ℕ) : ℝ) / N * m) = a + d := by
    rw [Nat.cast_add, Nat.cast_one]
    dsimp [a,d]
    ring
  have mono : Monotone (round : ℝ → ℤ) := by
    intro x y hxy
    rw [round_eq,round_eq]
    exact Int.floor_mono (by linarith)
  have ha := mono (show a + d ≤ a + 1 by linarith)
  have hb := mono (show a ≤ a + d + 1 by linarith)
  rw [round_add_one] at ha hb
  dsimp only
  rw [heq]
  change -1 ≤ round (a+d) - round a ∧ round (a+d) - round a ≤ 1
  omega

/-- Segment following for any choice of allowed region and margin. -/
theorem grid_walk {Ω : Set ℂ} (R : ℂ → Prop) {r : ℝ}
    (hv : ‖v b θ‖ ≤ r) (hw : ‖w b θ‖ ≤ r)
    (hi : ∀ z, R z → z ∈ Ω)
    (hc : ∀ (t : ℝ) (z : ℂ), 0 ≤ t → t ≤ 1 →
      ‖z - ((1-t) • x + t • y)‖ ≤ r → R z)
    (hs : ∀ x y : ℂ, R x → R y → ∀ {m n : ℤ}, -1 ≤ m ∧ m ≤ 1 → -1 ≤ n ∧ n ≤ 1 →
      y = x + (m • v b θ + n • w b θ) → Road b θ Ω x y 0)
    (ht : y-x ∈ grid b θ) : Road b θ Ω x y 0 := by
  obtain ⟨m,n,ht⟩ := ht
  let N := m.natAbs + n.natAbs + 1
  have hN : 0 < N := Nat.succ_pos _
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let t := fun i : ℕ => (i : ℝ) / N
  let a := fun i => t i * m
  let d := fun i => t i * n
  let z := fun i => x + snap b θ (a i) (d i)
  have hz (i : ℕ) (hi : i ≤ N) : R (z i) := by
    have ht₀ : 0 ≤ t i := by unfold t; positivity
    have ht₁ : t i ≤ 1 := (div_le_iff₀ hN').mpr (by rw [one_mul]; exact_mod_cast hi)
    apply hc _ _ ht₀ ht₁
    have he : (1-t i) • x + t i • y = x + (a i • v b θ + d i • w b θ) := by
      unfold a d
      rw [mul_smul,mul_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,
          ← smul_add, ← ht, sub_smul, one_smul, smul_sub]
      abel
    rw [he, show z i = x + snap b θ (a i) (d i) from rfl, add_sub_add_left_eq_sub]
    exact snap_bound hv hw (a i) (d i)
  have hw (i : ℕ) (hN₀ : i ≤ N) : Road b θ Ω x (z i) 0 := by
    induction i with
    | zero =>
      have h₀ : z 0 = x := by simp [z,a,d,t,snap]
      rw [h₀]
      exact .stay x
    | succ i ih =>
      have hi' : i ≤ N := by omega
      have hm := consecutive hN i (m := m) (by unfold N; omega)
      have hn := consecutive hN i (m := n) (by unfold N; omega)
      have hp : z (i+1) = z i + ((round (a (i+1)) - round (a i)) • v b θ +
          (round (d (i+1)) - round (d i)) • w b θ) := by
        simp only [z,snap,sub_smul]
        abel
      exact (ih hi').translated (hs _ _ (hz i hi') (hz (i+1) hN₀) hm hn hp)
        (hi _ (hz i hi'))
  have hend : z N = y := by
    have h₁ : t N = 1 := div_self hN'.ne'
    simp only [z,snap,a,d,h₁,one_mul,round_intCast, ← ht, add_sub_cancel]
  rw [← hend]
  exact hw _ le_rfl

theorem grid_route (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P (2*stride θ) x) (hy : Room P (2*stride θ) y) (ht : y-x ∈ grid b θ) :
    Road b θ (interior P) x y 0 := by
  refine grid_walk (Room P (stride θ)) (v_small hb h) (w_small hb h)
    (fun _ hz => hz.inside h.width) ?_ (fun _ _ => grid_step H hb h) ht
  intro t z ht₀ ht₁ hz
  exact (Room.mix H hx hy ht₀ ht₁).nudge (by linarith)

end Ngon.Six.Transport
