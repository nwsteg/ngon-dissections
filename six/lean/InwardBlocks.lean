import Generated
import QuadrantTurn

/-!
# Shrinking a patch in one signed identity

Both new patches are closer to the centre. For a negative turn,
start the triple at the last image and read it backwards.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate
open RegThree

def layer (N n : ℕ) (b : ℝ) (k : ℕ) :=
  {z | z ∈ shape N ∧ ‖z-O‖ ^ 2 ≤ (6/10:ℝ)^2 + k * gain n b}

structure Data (N n : ℕ) (b : ℝ) : Prop where
  sides : 7 ≤ n
  size : n ≤ N
  divides : n ∣ N
  order : Order n
  offset : tiny b

variable {n N k : ℕ} {b θ a r s u : ℝ} {U P : Set ℂ}

theorem layer_space (N n : ℕ) (b : ℝ) (k : ℕ) : layer N n b k ⊆ shape N :=
  fun _ h => h.1

theorem Data.full (h : Data N n b) : ∃ k, shape N ⊆ layer N n b k := by
  have hp := gain_pos h.sides h.offset
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / gain n b)
  have hh := (div_lt_iff₀ hp).mp hm
  refine ⟨m,fun z hz => ⟨hz,?_⟩⟩
  have hx : ‖z-O‖ ≤ 1 := OddFour.body_size hz
  nlinarith [norm_nonneg (z-O)]

theorem Data.drop (h : Data N n b)
    (hr : Sign r) (hs : Sign s) (ha : a = alpha n ∨ a = 2*alpha n)
    (hu : U ⊆ layer N n b (k+1)) (hq : ∀ z ∈ U, quadrant r s z) :
    arc (centre (s*b)) (face r s * (2*a)) '' U ⊆ layer N n b k := by
  rintro _ ⟨z,hz,rfl⟩
  have hp := gain_pos h.sides h.offset
  obtain ⟨hm,hc⟩ := inward_pair h.sides h.size h.divides h.offset hr hs ha (hq z hz) (hu hz).1
  refine ⟨hm,?_⟩
  rcases hc with hc|hc
  · have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp.le
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr hc).trans (by linarith)
  · have hh := (hu hz).2
    rw [Nat.cast_succ] at hh
    linarith

theorem backward_block (hu : axis b u) (hc : Cut U) (h₀ : U ⊆ P)
    (h₁ : arc (centre u) (-θ) '' U ⊆ P)
    (h₂ : arc (centre u) (-(2*θ)) '' U ⊆ P) :
    Legal P b θ (ink U + ink (arc (centre u) (-θ) '' U) +
      ink (arc (centre u) (-(2*θ)) '' U)) := by
  let W := arc (centre u) (-(2*θ)) '' U
  have he : arc (centre u) θ '' W = arc (centre u) (-θ) '' U := by
    simp only [W,image_image,← arc_add,show θ + -(2*θ) = -θ by ring]
  have he' : arc (centre u) (2*θ) '' W = U := by
    simp [W,image_image,arc_cancel]
  have hh := Legal.block (θ := θ) (U := W) hu (hc.turned (centre u) (-(2*θ))) h₂ (he.subset.trans h₁) (he'.subset.trans h₀)
  change Legal P b θ (ink W + ink (arc (centre u) θ '' W) + ink (arc (centre u) (2*θ) '' W)) at hh
  rw [he,he',add_comm (ink W),add_comm _ (ink U),← add_assoc] at hh
  exact hh

theorem signed_block (ho : Order n) (hd : Sign r) (hu : axis b u) (hc : Cut U)
    (h₀ : U ⊆ P) (h₁ : arc (centre u) (r*angle n) '' U ⊆ P)
    (h₂ : arc (centre u) (r*(2*angle n)) '' U ⊆ P) :
    Generated b (angle n) (Views.revolve (centre u) (r*angle n)) ∧
    Generated b (angle n) (Views.revolve (centre u) (r*(2*angle n))) ∧
    Legal P b (angle n) (ink U + ink (arc (centre u) (r*angle n) '' U) +
      ink (arc (centre u) (r*(2*angle n)) '' U)) := by
  have h : Generated b (angle n) (Views.revolve (centre u) (r*angle n)) := by
    rcases hd with rfl|rfl
    · rw [one_mul]; exact generated_turn ho hu
    · rw [neg_one_mul]
      have he : Views.revolve (centre u) (-angle n) =
          (Views.revolve (centre u) (angle n)).symm := by ext x : 1; rfl
      rw [he]
      exact (generated_turn ho hu).symm
  refine ⟨h,?_,?_⟩
  · have he : Views.revolve (centre u) (r*(2*angle n)) =
        (Views.revolve (centre u) (r*angle n)).trans (Views.revolve (centre u) (r*angle n)) := by
      ext x : 1
      change arc _ _ _ = arc _ _ (arc _ _ _)
      rw [← arc_add,two_mul,mul_add]
    rw [he]
    exact h.trans h
  · rcases hd with rfl|rfl
    · simp only [one_mul] at h₁ h₂ ⊢
      exact .block hu hc h₀ h₁ h₂
    · simp only [neg_one_mul] at h₁ h₂ ⊢
      exact backward_block hu hc h₀ h₁ h₂

theorem Data.shrink (h : Data N n b) (hr : Sign r) (hs : Sign s)
    (hc : Cut U) (hu : U ⊆ layer N n b (k+1)) (hq : ∀ z ∈ U, quadrant r s z) :
    ∃ g m : Iso, Generated b (angle n) g ∧ Generated b (angle n) m ∧
      g '' U ⊆ layer N n b k ∧ m '' U ⊆ layer N n b k ∧
      Legal (shape N) b (angle n) (ink U + ink (g '' U) + ink (m '' U)) := by
  have h₁ := h.drop hr hs (Or.inl rfl) hu hq
  have h₂ := h.drop hr hs (Or.inr rfl) hu hq
  rw [← alpha_eq] at h₁ h₂
  obtain ⟨hg,hm,he⟩ := signed_block h.order (hr.face hs) (hs.axis b) hc
    (hu.trans (layer_space ..)) (h₁.trans (layer_space ..)) (h₂.trans (layer_space ..))
  exact ⟨_,_,hg,hm,h₁,h₂,he⟩

end Ngon.Six.Transport.Tight
