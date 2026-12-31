import GridSlice
import BandTransport

/-!
# Divisibility of the two kinds of cell

Modulo the permitted signed rows, a triangle with k divisions is k
copies of the small triangle and k choose 2 copies of the unit box.
For k = 2r both coefficients are multiples of r.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)

variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ} {m : Iso}
variable {f g : ℂ → ℤ}
variable {L : Axes} {v w : ℂ}

theorem Setup.column (h : Setup N n r b)
    (hs : Shift b (angle n) w) (hw : L.acts w 0 1) (k : ℕ)
    (hx : big L (k+1) ⊆ shape N) :
    Built (shape N) b (angle n) r
      (ink (col L k) - (k • ink (L.box 0 0) + ink (big L 1))) := by
  induction k with
  | zero =>
    rw [zero_col,zero_smul,zero_add,sub_self]
    exact .zero
  | succ k ih =>
    have hh := ih ((big_mono L (by omega)).trans hx)
    have ht := h.transport (generated_shift hs) (col_cut L k)
      ((col_mono L (by omega)).trans hx) (by
        change (fun z => z+w) '' col L k ⊆ shape N
        rw [next_col hw]
        exact sdiff_subset.trans ((col_mono L le_rfl).trans hx))
    rw [col_step hw,succ_nsmul]
    change Built _ _ _ _ (ink (col L k) - ink ((fun z => z+w) '' col L k)) at ht
    convert hh.sub ht using 1
    abel

theorem Setup.triangle_sum (h : Setup N n r b)
    (ht : Shift b (angle n) v) (hs : Shift b (angle n) w)
    (hv : L.acts v 1 0) (hw : L.acts w 0 1) (k : ℕ) (hx : big L k ⊆ shape N) :
    Built (shape N) b (angle n) r (ink (big L k) -
      (k • ink (big L 1) + k.choose 2 • ink (L.box 0 0))) := by
  induction k with
  | zero =>
    have hz : ink (∅ : Set ℂ) = 0 := by funext z; simp [ink]
    rw [zero_big,hz,Nat.choose_zero_succ,zero_smul,zero_smul,zero_add,sub_self]
    exact .zero
  | succ k ih =>
    have hd := (big_mono L (Nat.le_succ k)).trans hx
    have hf := h.transport (generated_shift ht) (big_cut L k) hd (by
      change (fun z => z+v) '' big L k ⊆ shape N
      rw [next_big hv]
      exact sdiff_subset.trans hx)
    change Built _ _ _ _ (ink (big L k) - ink ((fun z => z+v) '' big L k)) at hf
    rw [big_step hv,succ_nsmul,Nat.choose_succ_succ,Nat.choose_one_right,add_smul]
    convert ((ih hd).add (h.column hs hw k hx)).sub hf using 1
    abel

theorem Setup.triangle (h : Setup N n r b)
    (ht : Shift b (angle n) v) (hs : Shift b (angle n) w)
    (hv : L.acts v 1 0) (hw : L.acts w 0 1) (hx : big L (2*r) ⊆ shape N) :
    Built (shape N) b (angle n) r (ink (big L (2*r))) := by
  have he := h.triangle_sum ht hs hv hw _ hx
  have hr := h.count
  have h₁ := (h.copies (big_cut L 1) ((big_mono L (by omega)).trans hx)).nat 2
  have h₂ := (h.copies (Axes.box_cut L 0 0) ((box_sub L (by omega)).trans hx)).nat (2*r-1)
  have hc : (2*r).choose 2 = (2*r-1)*r := by
    rw [Nat.choose_two_right,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_comm]
  rw [← mul_smul] at h₁ h₂
  rw [hc] at he
  simpa only [sub_add_cancel] using he.add (h₁.add h₂)

end Ngon.Six.Bands
