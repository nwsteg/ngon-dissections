import SlantedGrid
import Mathlib.Tactic.LinearCombination

/-!
# The two basis translations with one step of clearance

Run a block about one centre, then an opposite block about the other.
During the second block the original turn is already being unwound.
The same estimate applies in both orders and both senses.
-/
noncomputable section
namespace Ngon.Six.Transport
open Complex Set
open scoped ComplexConjugate

variable {P : Set ℂ} {b θ u c : ℝ} {x : ℂ}

theorem short_strict (H : Region P) (hb : Allowed b) (h : Small θ) (hu : axis b u)
    (hx : x ∈ P) {t : ℝ} (ht : |t| ≤ 3*θ) : ‖arc (centre u) t x - x‖ < stride θ := by
  have hm : ‖x-centre u‖ ≤ 19/10 :=
    (norm_sub_le _ _).trans (by linarith [H.large hx, centre_norm hb hu])
  have hd := (close_circle t).trans ht
  rw [show arc (centre u) t x - x = (circle t - 1) * (x-centre u) by unfold arc; ring, norm_mul]
  exact (mul_le_mul hd hm (norm_nonneg _) (by linarith [h.pos])).trans_lt
    (by unfold stride; linarith [h.pos])

theorem short (H : Region P) (hb : Allowed b) (h : Small θ) (hu : axis b u)
    (hx : x ∈ P) {t : ℝ} (ht : |t| ≤ 3*θ) : ‖arc (centre u) t x - x‖ ≤ stride θ :=
  (short_strict H hb h hu hx ht).le

theorem short_up (H : Region P) (hb : Allowed b) (h : Small θ) (hu : axis b u)
    (hx : Room P (stride θ) x) :
    Road b θ (interior P) x (arc (centre u) (3*θ) x) 1 := by
  have hi {t : ℝ} (ht : |t| ≤ 3*θ) :=
    hx.nearby (short_strict H hb h hu (hx.mem h.width.le) ht)
  exact .block hu (hi (abs_le.mpr (by constructor <;> linarith [h.pos])))
    (hi (abs_le.mpr (by constructor <;> linarith [h.pos])))

theorem short_down (H : Region P) (hb : Allowed b) (h : Small θ) (hu : axis b u)
    (hx : Room P (stride θ) x) :
    Road b θ (interior P) x (arc (centre u) (-(3*θ)) x) (-1) := by
  have hi {t : ℝ} (ht : |t| ≤ 3*θ) :=
    hx.nearby (short_strict H hb h hu (hx.mem h.width.le) ht)
  exact .backward hu (hi (abs_le.mpr (by constructor <;> linarith [h.pos])))
    (hi (abs_le.mpr (by constructor <;> linarith [h.pos])))

theorem unwind (a d x : ℂ) (t r : ℝ) :
    arc a r (arc d t x) - x =
      (circle (r+t)-1)*(x-d) + (1-circle r)*(a-d) := by
  unfold arc
  rw [circle_add]
  ring

theorem midway (H : Region P) (hb : Allowed b) (h : Small θ)
    (hu : axis b u) (hc : axis b c) (hx : Room P (stride θ) x)
    {t r : ℝ} (ht : |r+t| + |r| ≤ 3*θ) :
    arc (centre u) r (arc (centre c) t x) ∈ interior P := by
  have hd : ‖x-centre c‖ ≤ 19/10 := (norm_sub_le _ _).trans
    (by linarith [H.large (hx.mem h.width.le),centre_norm hb hc])
  have he : ‖centre u - centre c‖ ≤ 19/10 := (norm_sub_le _ _).trans
    (by linarith [centre_norm hb hu,centre_norm hb hc])
  apply hx.nearby
  rw [unwind]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_mul,norm_sub_rev (1 : ℂ)]
  have ha := mul_le_mul (close_circle (r+t)) hd (norm_nonneg _) (abs_nonneg _)
  have hb' := mul_le_mul (close_circle r) he (norm_nonneg _) (abs_nonneg _)
  unfold stride
  linarith only [ht,ha,hb',h.pos]

theorem zig (H : Region P) (hb : Allowed b) (h : Small θ)
    (hu : axis b u) (hc : axis b c) (hx : Room P (stride θ) x) :
    Road b θ (interior P) x (x + (1-E θ)*(centre u-centre c)) 0 := by
  let y := arc (centre c) (-(3*θ)) x
  have hy : y ∈ interior P := hx.nearby (short_strict H hb h hc (hx.mem h.width.le)
    (abs_le.mpr (by constructor <;> linarith [h.pos])))
  have ha : arc (centre u) (3*θ) y = x + (1-E θ)*(centre u-centre c) := by
    have he := unwind (centre u) (centre c) x (-(3*θ)) (3*θ)
    rw [add_neg_cancel,circle_zero,sub_self,zero_mul,zero_add] at he
    unfold y E
    linear_combination he
  rw [← ha]
  have hi {r : ℝ} (hr : 0 < r) (hr' : r ≤ 3*θ) : arc (centre u) r y ∈ interior P :=
    midway H hb h hu hc hx (by rw [abs_of_nonpos (by linarith : r + -(3*θ) ≤ 0),abs_of_pos hr]; linarith)
  exact (short_down H hb h hc hx).append (.block hu
    (hi h.pos (by linarith [h.pos])) (hi (by linarith [h.pos]) (by linarith [h.pos]))) hy

theorem zag (H : Region P) (hb : Allowed b) (h : Small θ)
    (hu : axis b u) (hc : axis b c) (hx : Room P (stride θ) x) :
    Road b θ (interior P) x (x + (1-conj (E θ))*(centre u-centre c)) 0 := by
  let y := arc (centre c) (3*θ) x
  have hy : y ∈ interior P := hx.nearby (short_strict H hb h hc (hx.mem h.width.le)
    (abs_le.mpr (by constructor <;> linarith [h.pos])))
  have ha : arc (centre u) (-(3*θ)) y = x + (1-conj (E θ))*(centre u-centre c) := by
    have he := unwind (centre u) (centre c) x (3*θ) (-(3*θ))
    rw [neg_add_cancel,circle_zero,sub_self,zero_mul,zero_add,circle_neg] at he
    unfold y E
    linear_combination he
  rw [← ha]
  have hi {r : ℝ} (hr : 0 < r) (hr' : r ≤ 3*θ) : arc (centre u) (-r) y ∈ interior P :=
    midway H hb h hu hc hx (by rw [abs_of_nonneg (by linarith : 0 ≤ -r + 3*θ),abs_neg,abs_of_pos hr]; linarith)
  exact (short_up H hb h hc hx).append (.backward hu
    (hi h.pos (by linarith [h.pos])) (hi (by linarith [h.pos]) (by linarith [h.pos]))) hy

theorem step_v (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P (stride θ) x) : Road b θ (interior P) x (x + v b θ) 0 :=
  zig H hb h (.inl rfl) (.inr rfl) hx

theorem step_m (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P (stride θ) x) {m : ℤ} (hm : -1 ≤ m ∧ m ≤ 1) :
    Road b θ (interior P) x (x + m • v b θ) 0 := by
  rcases show m = 0 ∨ m = 1 ∨ m = -1 by omega with rfl|rfl|rfl
  · simp only [zero_smul,add_zero]; exact .stay _
  · rw [one_smul]; exact step_v H hb h hx
  · rw [neg_smul,one_smul,v,← mul_neg,neg_sub]
    exact zig H hb h (.inr rfl) (.inl rfl) hx

theorem step_n (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P (stride θ) x) {m : ℤ} (hm : -1 ≤ m ∧ m ≤ 1) :
    Road b θ (interior P) x (x + m • w b θ) 0 := by
  have hw : w b θ = (1-conj (E θ)) * (centre (-b) - centre b) := by
    have he := inv_mul_cancel₀ (E_ne θ)
    rw [inv_eq_conj (E_norm θ)] at he
    unfold w v
    linear_combination (centre (-b) - centre b) * he
  rw [hw]
  rcases show m = 0 ∨ m = 1 ∨ m = -1 by omega with rfl|rfl|rfl
  · simp only [zero_smul,add_zero]; exact .stay _
  · rw [one_smul]; exact zag H hb h (.inr rfl) (.inl rfl) hx
  · rw [neg_smul,one_smul,← mul_neg,neg_sub]
    exact zag H hb h (.inl rfl) (.inr rfl) hx

end Ngon.Six.Transport
