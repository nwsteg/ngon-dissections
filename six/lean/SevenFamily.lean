import CountChain

/-!
# Applying the count to exactly the six previously constructed placements
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open RegThree
open Transport.Tight (O place tiny)
open Views (Slots)

def moves (b : ℝ) := place b (angle 7)

def front {K : Type*} (f : ℂ → K) (x : ℂ) := f (x+O)
def back {K : Type*} (f : ℂ → K) (x : ℂ) := f (conj x+O)

variable {b : ℝ} {K : Type*} {d : ℝ}

theorem turns_mirror (d : ℝ) (x : ℂ) :
    conj ((turn (-d)).symm x) = turn d (conj x) := by
  have he := mirror_turn d ((turn (-d)).symm x)
  rw [IsometryEquiv.apply_symm_apply] at he
  rw [he,IsometryEquiv.apply_symm_apply]

theorem first_three (b : ℝ) (x : ℂ) :
    moves b (false,0) (x+O) = x ∧
    moves b (false,1) (x+O) = turn (delta b) x ∧
    moves b (false,2) (x+O) = turn (delta b) (turn (delta b) x) := by
  simp [moves,Transport.Tight.place_apply,Views.motion_at,Transport.arc_zero,
    two_mul,Transport.arc_add,turn_arc]

theorem safe [Zero K] {f : ℂ → K}
    (h : ∀ x, f x ≠ 0 → ∀ i, moves b i x ∈ P) :
    Safe (delta b) (front f) (back f) := by
  have hh (x : ℂ) (hx : f (x+O) ≠ 0) :
      x ∈ P ∧ turn (delta b) x ∈ P ∧ turn (delta b) (turn (delta b) x) ∈ P := by
    obtain ⟨h₀,h₁,h₂⟩ := first_three b x
    exact ⟨h₀ ▸ h _ hx (false,0),h₁ ▸ h _ hx (false,1),h₂ ▸ h _ hx (false,2)⟩
  refine ⟨hh,?_⟩
  intro x hx
  have hw := hh (conj x) hx
  simpa only [← turns_mirror,mirrored] using hw

theorem two_back (b : ℝ) (z : ℂ) :
    arc (Transport.centre b) (-(2*angle 7)) (z+O) =
      (turn (delta b)).symm ((turn (delta b)).symm z) + O := by
  rw [two_mul,neg_add,Transport.arc_add,turn_inverse,turn_inverse]

theorem backwards (b : ℝ) (s : Bool) (i : Fin 3) (x : ℂ) :
    (moves b (s,i)).symm x = arc (Transport.centre b) (-(i.val * angle 7))
      ((if s then conj x else x)+O) := by
  have he : (moves b (s,i)).symm x = (Views.motions b (angle 7) (s,i)).symm (x+O) := by
    apply (moves b (s,i)).injective
    rw [IsometryEquiv.apply_symm_apply,moves,Transport.Tight.place_apply,
      IsometryEquiv.apply_symm_apply,add_sub_cancel_right]
  rw [he,Views.inverse_at,map_add,Transport.Tight.conj_O]
  cases s <;> rfl

theorem sum [AddCommMonoid K] (b : ℝ) (f : ℂ → K) (x : ℂ) :
    ∑ i, f ((moves b i).symm x) = total (delta b) (front f) (back f) x := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp [Fin.sum_univ_three,backwards,Transport.arc_zero,turn_inverse,two_back,
    total,front,back,mirror_turn]

theorem bounds (h : tiny b) : 0 < delta b ∧ delta b ≤ 10/11 := by
  have hs := OddFour.sin_pos (by decide : 5 ≤ 7)
  refine ⟨mul_pos (by linarith) h.1,?_⟩
  unfold delta
  nlinarith [h.1,h.2,Real.sin_le_one (alpha 7)]

end Ngon.Six.Seven
