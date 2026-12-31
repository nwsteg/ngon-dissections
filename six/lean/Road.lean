import Inward

/-!
# Routes with specified endpoints

The integer records the total turn in blocks of three. Internal
positions, including joins, must lie in Ω. Both endpoints can be
on its boundary.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Complex
open scoped ComplexConjugate

def axis (b u : ℝ) := u = b ∨ u = -b
def E (θ : ℝ) := circle (3*θ)
def move (θ : ℝ) (j : ℤ) (x y z : ℂ) := y + E θ ^ j * (z-x)

inductive Road (b θ : ℝ) (Ω : Set ℂ) : ℂ → ℂ → ℤ → Prop
  | stay (x : ℂ) : Road b θ Ω x x 0
  | block {x : ℂ} {u : ℝ} (ha : axis b u)
      (h₁ : arc (centre u) θ x ∈ Ω) (h₂ : arc (centre u) (2*θ) x ∈ Ω) :
      Road b θ Ω x (arc (centre u) (3*θ) x) 1
  | reverse {x y : ℂ} {j : ℤ} (h : Road b θ Ω x y j) :
      Road b θ Ω y x (-j)
  | append {x y z : ℂ} {j k : ℤ} (p : Road b θ Ω x y j)
      (q : Road b θ Ω y z k) (hy : y ∈ Ω) : Road b θ Ω x z (j+k)

variable {b θ u : ℝ} {x y z : ℂ} {j k : ℤ} {Ω : Set ℂ}

theorem E_norm (θ : ℝ) : ‖E θ‖ = 1 := circle_norm _

theorem E_ne (θ : ℝ) : E θ ≠ 0 := by
  intro h
  have hs := E_norm θ
  simp [h] at hs

@[simp] theorem move_id (θ : ℝ) (x : ℂ) : move θ 0 x x = id := by
  funext z
  simp [move]

@[simp] theorem move_source (θ : ℝ) (x y : ℂ) (j : ℤ) : move θ j x y x = y := by
  simp [move]

theorem move_join (θ : ℝ) (j k : ℤ) (x y z t : ℂ) :
    move θ k y z (move θ j x y t) = move θ (j+k) x z t := by
  simp only [move, add_sub_cancel_left, zpow_add₀ (E_ne θ)]
  ring

theorem move_back (θ : ℝ) (j : ℤ) (x y t : ℂ) :
    move θ (-j) y x (move θ j x y t) = t := by
  rw [move_join, add_neg_cancel, move_id]
  rfl

theorem move_block (θ : ℝ) (a x : ℂ) :
    move θ 1 x (arc a (3*θ) x) = arc a (3*θ) := by
  funext t
  simp only [move, zpow_one, E, arc]
  ring

theorem move_cont (θ : ℝ) (j : ℤ) (x y : ℂ) : Continuous (move θ j x y) := by
  unfold move
  fun_prop

theorem arc_cancel (a x : ℂ) (t : ℝ) : arc a t (arc a (-t) x) = x := by
  rw [← arc_add, add_neg_cancel, arc_zero]

theorem Road.backward (ha : axis b u) (h₁ : arc (centre u) (-θ) x ∈ Ω)
    (h₂ : arc (centre u) (-(2*θ)) x ∈ Ω) :
    Road b θ Ω x (arc (centre u) (-(3*θ)) x) (-1) := by
  have h : Road b θ Ω (arc (centre u) (-(3*θ)) x)
      (arc (centre u) (3*θ) (arc (centre u) (-(3*θ)) x)) 1 := by
    apply Road.block ha
    · rw [← arc_add, show θ + -(3*θ) = -(2*θ) by ring]
      exact h₂
    · rw [← arc_add, show 2*θ + -(3*θ) = -θ by ring]
      exact h₁
  rw [arc_cancel] at h
  exact h.reverse

theorem Road.mono (h : Road b θ Ω x y j) {W : Set ℂ} (hw : Ω ⊆ W) : Road b θ W x y j := by
  induction h with
  | stay => exact .stay _
  | block ha hx hy => exact .block ha (hw hx) (hw hy)
  | reverse _ ih => exact ih.reverse
  | append _ _ hy ih ig => exact ih.append ig (hw hy)

theorem Road.translated (p : Road b θ Ω x y 0) (q : Road b θ Ω y z 0) (hy : y ∈ Ω) :
    Road b θ Ω x z 0 := p.append q hy

theorem Road.undo (p : Road b θ Ω x y 0) : Road b θ Ω y x 0 := p.reverse

/-- The two possible senses of a single block. -/
theorem Road.three (ha : axis b u) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h₁ : arc (centre u) (s*θ) x ∈ Ω) (h₂ : arc (centre u) (s*(2*θ)) x ∈ Ω) :
    ∃ j, Road b θ Ω x (arc (centre u) (s*(3*θ)) x) j := by
  rcases hs with rfl|rfl
  · simp only [one_mul] at *
    exact ⟨_,.block ha h₁ h₂⟩
  · simp only [neg_one_mul] at *
    exact ⟨_,.backward ha h₁ h₂⟩

theorem Road.arc_run (ha : axis b u) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : 0 < θ) (l : ℕ)
    (hw : ∀ t : ℝ, 0 < t → t ≤ l * (3*θ) → arc (centre u) (s*t) x ∈ Ω) :
    ∃ j, Road b θ Ω x (arc (centre u) (s*(l*(3*θ))) x) j := by
  induction l with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,arc_zero]
    exact ⟨_,.stay x⟩
  | succ l ih =>
    simp only [Nat.cast_succ, add_mul, one_mul] at hw ⊢
    have h₁ : arc (centre u) (s*θ) (arc (centre u) (s*(l*(3*θ))) x) ∈ Ω := by
      rw [← arc_add, ← mul_add]
      exact hw _ (by positivity) (by linarith)
    have h₂ : arc (centre u) (s*(2*θ)) (arc (centre u) (s*(l*(3*θ))) x) ∈ Ω := by
      rw [← arc_add, ← mul_add]
      exact hw _ (by positivity) (by linarith)
    obtain ⟨k,hk⟩ := Road.three ha hs h₁ h₂
    rw [← arc_add, ← mul_add, add_comm (3*θ)] at hk
    by_cases hl : l = 0
    · subst l
      simp only [Nat.cast_zero,zero_mul,mul_zero,arc_zero] at *
      exact ⟨_,hk⟩
    obtain ⟨j,hj⟩ := ih (fun t h h' => hw t h (by linarith))
    exact ⟨_,hj.append hk (hw _ (by positivity) (by linarith))⟩


/-- Any sufficiently short positive step can be repeated in triples to
reach a prescribed interval of arc lengths. -/
theorem length_choice (ht : 0 < θ) (ht' : θ ≤ 1/2000) :
    ∃ l : ℕ, 198/1000 ≤ l * (3*θ) ∧ l * (3*θ) ≤ 1/5 := by
  let r := (198/1000)/(3*θ)
  have hd : 0 < 3*θ := by positivity
  refine ⟨⌈r⌉₊, ?_, ?_⟩
  · exact (div_le_iff₀ hd).mp (Nat.le_ceil r)
  · have he : (⌈r⌉₊ : ℝ) - 1 < r := by
      have : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by unfold r; positivity)
      linarith
    linarith [(lt_div_iff₀ hd).mp he]

theorem escape {P : Set ℂ} (h : Region P) (hb : Allowed b)
    (ht : 0 < θ) (ht' : θ ≤ 1/2000) (hx : x ∈ P) :
    ∃ y j, Road b θ (interior P) x y j ∧ Room P depth y := by
  rcases enter h hx hb with hi|⟨u,s,hu,hs,harc⟩
  · exact ⟨x,0,.stay x,hi⟩
  obtain ⟨l,hl,hr⟩ := length_choice ht ht'
  obtain ⟨j,hj⟩ := Road.arc_run (θ := θ) (b := b) (x := x) (Ω := interior P) (u := u) hu hs ht l
    (fun t h₁ h₂ => (harc t h₁ (h₂.trans hr)).1)
  exact ⟨_,j,hj,(harc _ (by linarith) hr).2 hl⟩

end Ngon.Six.Transport
