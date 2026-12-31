import Clearance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Safe initial arcs

Short enough parts of a circular arc are convex combinations of an
initial tangent segment and the centre. Both latter points have room.
-/
noncomputable section
namespace Ngon.Six.Transport
open Complex Set Real
open scoped ComplexConjugate

def circle (t : ℝ) := Complex.exp ((t : ℂ) * I)
def arc (a : ℂ) (t : ℝ) (x : ℂ) := a + circle t * (x-a)
def margin (t : ℝ) := Real.sin t * (23/1000)
def depth : ℝ := 45/10000

theorem circle_norm (t : ℝ) : ‖circle t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem circle_zero : circle 0 = 1 := by simp [circle]

theorem circle_add (t s : ℝ) : circle (t+s) = circle t * circle s := by
  simp [circle,add_mul,Complex.exp_add]

theorem circle_neg (t : ℝ) : circle (-t) = conj (circle t) := by
  rw [← Complex.inv_eq_conj (circle_norm t)]
  simp [circle,Complex.exp_neg]

theorem arc_zero (x a : ℂ) : arc a 0 x = x := by simp [arc, circle_zero]

theorem arc_add (x a : ℂ) (t s : ℝ) : arc a (t+s) x = arc a t (arc a s x) := by
  simp [arc, circle_add, mul_assoc]

theorem margin_pos {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/5) : 0 < margin t :=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three])) (by norm_num)

theorem depth_pos : 0 < depth := by unfold depth; norm_num
theorem depth_le : depth ≤ 5/1000 := by unfold depth; norm_num

theorem margin_bound {t : ℝ} (ht : 198/1000 ≤ t) (hs : t ≤ 1/5) : depth ≤ margin t := by
  have h₀ : 0 < t := by linarith
  have ht' : t^3 ≤ (1/5:ℝ)^3 := pow_le_pow_left₀ h₀.le hs _
  unfold depth margin
  linarith [Real.sin_ge_sub_cube h₀.le]

private theorem combine {t s u : ℝ} (hs : s = 1 ∨ s = -1)
    (hu : u ≠ 0) (hc : Real.cos t ≠ 0) (p a : ℂ) :
    let f := Real.sin t / (u * Real.cos t)
    let y := p + ((s*u : ℝ) : ℂ) * I * (p-a)
    arc a (s*t) p = (1-(1-Real.cos t)) • ((1-f) • p + f • y) +
      (1-Real.cos t) • a := by
  have he : circle (s*t) = (Real.cos t : ℂ) + (s : ℂ) * (Real.sin t : ℂ) * I := by
    rw [circle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hs with rfl|rfl <;> simp
  dsimp only
  rw [arc,he]
  simp only [Complex.real_smul, ofReal_sub, ofReal_one, ofReal_mul, ofReal_div]
  have ha : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  have hb : (Real.cos t : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  field_simp
  ring

variable {P : Set ℂ} {p a : ℂ}

theorem arc_room (h : Region P) (hp : p ∈ P) (ha : a ∈ P)
    {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : 22/100 < u)
    (hy : Room P (u*(23/1000)) (p + ((s*u : ℝ) : ℂ) * I * (p-a)))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/5) :
    Room P (margin t) (arc a (s*t) p) := by
  have hc : 97/100 < Real.cos t := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hc' : 0 < Real.cos t := by linarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three])
  have hd := mul_pos (show 0 < u by linarith) hc'
  have hlo := div_pos hsin hd
  have hhi : Real.sin t / (u * Real.cos t) ≤ 1 := by
    rw [div_le_iff₀ hd]
    nlinarith [Real.sin_le ht.le]
  have hm := Room.weighted h hp hy hlo hhi
  have hh := Room.weighted h ha hm hc' (Real.cos_le_one t)
  rw [show Real.cos t * (Real.sin t / (u * Real.cos t) * (u*(23/1000))) = margin t by
        unfold margin; field_simp] at hh
  rw [combine hs (show u ≠ 0 by linarith) hc'.ne']
  rw [sub_sub_cancel,add_comm]
  exact hh

theorem enter (h : Region P) (hp : p ∈ P) {b : ℝ} (hb : Allowed b) :
    Room P depth p ∨
    ∃ u s : ℝ, (u = b ∨ u = -b) ∧ (s = 1 ∨ s = -1) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1/5 →
      arc (centre u) (s*t) p ∈ interior P ∧
      (198/1000 ≤ t → Room P depth (arc (centre u) (s*t) p)) := by
  rcases lt_or_ge ‖p‖ (893/1000) with hsmall|hbig
  · exact .inl ((h.inner hsmall).mono depth_le)
  obtain ⟨u,hu,v,hv,hp'⟩ := tangent hb (h.large hp) hbig
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*|v| = v := by
    by_cases hv' : 0 ≤ v
    · exact ⟨1,.inl rfl,by simp [abs_of_nonneg hv']⟩
    · exact ⟨-1,.inr rfl,by simp [abs_of_neg (lt_of_not_ge hv')]⟩
  refine .inr ⟨u,s,hu,hs,?_⟩
  intro t ht ht'
  have ha := (h.centre hb hu).mem (by norm_num)
  have hh := arc_room h hp ha hs hv
    (by rw [he]; exact fun v h' => h.small ((norm_add_le _ _).trans (by linarith))) ht ht'
  exact ⟨hh.inside (margin_pos ht ht'), fun hl => hh.mono (margin_bound hl ht')⟩

end Ngon.Six.Transport
