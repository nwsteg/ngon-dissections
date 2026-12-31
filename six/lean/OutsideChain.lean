import SeventhTurn

/-!
# Six forbidden positions along one side of the heptagon

Let x lie in a strip of depth d/5 along the side D²,D³.
Write y = T x and z = H y. We list all the exclusions needed for
the count. They use the same supporting line, rotated as needed.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate

def shallow (d : ℝ) (x : ℂ) := (D*x).re < G + d/5

structure Blockers (d : ℝ) (x y z : ℂ) : Prop where
  before : (turn d).symm x ∉ P
  afterH : turn (-d) x ∉ P
  beforeH : (turn (-d)).symm ((turn (-d)).symm x) ∉ P
  afterZ : turn (-d) z ∉ P
  beforeZ : (turn d).symm z ∉ P
  last : turn d (turn d z) ∉ P

variable {x y z : ℂ} {d : ℝ}

theorem shallow.outside (hx : shallow d x) (hd : 0 < d)
    (k : ℕ) (t : ℂ) (ht : t.re ≤ -(1/5)) {w : ℂ}
    (hw : D^k * w = D*x + d*t) : w ∉ P := by
  intro hp
  have hh := left (rotate hp k)
  rw [hw,add_re,mul_re (d : ℂ),ofReal_im,ofReal_re,zero_mul,sub_zero] at hh
  unfold shallow at hx
  linarith [mul_le_mul_of_nonneg_left ht hd.le]

private theorem d8 : D^8 = D := by rw [pow_succ,power,one_mul]
private theorem d9 : D^9 = D^2 := by rw [pow_succ,d8,sq]
private theorem d10 : D^10 = D^3 := by rw [pow_succ,d9,← pow_succ]
private theorem d11 : D^11 = D^4 := by rw [pow_succ,d10,← pow_succ]

theorem shallow.block (hx : shallow d x) (hd : 0 < d)
    (hy : y = turn d x) (hz : z = turn (-d) y) : Blockers d x y z := by
  have hc : (D^4).re ≤ -(1/5) := by rw [fourth]; linarith [leftward]
  have hb : (D^5).re ≤ -(1/5) := by rw [fifth]; exact west.le
  have hD : D ≠ 0 := by intro h; have hw := unit; simp [h] at hw
  constructor
  · apply hx.outside hd 2 (D^5) hb
    rw [sq,mul_assoc,undo_at]
    ring
  · apply hx.outside hd 0 (D^4) hc
    rw [pow_zero,one_mul,mate_at]
  · apply hx.outside hd 3 (-(D^6+D^5)) (by rw [neg_re,add_re,sixth,fifth]; linarith [east])
    rw [pow_succ, mul_assoc, mate_undo_at, mul_sub, sq, mul_assoc, mate_undo_at]
    ring
  · apply hx.outside hd 5 (-D^4+D^3+D^2) (by
      rw [add_re,add_re,neg_re,fourth,← G,← B]; linarith [west])
    rw [hz,hy,mate_at,mate_at,turn_at]
    ring_nf
    rw [d8,d9,d10,d11]
  · apply hx.outside hd 0 (-D^4+2*D^3) (by
      rw [two_mul,add_re,add_re,neg_re,fourth,← G]
      linarith [leftward])
    rw [pow_zero,one_mul]
    apply mul_left_cancel₀ hD
    rw [undo_at,hz,hy,mate_at,turn_at]
    ring
  · apply hx.outside hd 4 (-D^4+D^3-D^2-D) (by
      rw [sub_re,sub_re,add_re,neg_re,fourth,← G,← B,← A]
      linarith [east])
    rw [hz,hy,turn_at,turn_at,mate_at,turn_at]
    ring_nf
    rw [d8,d9,d10,d11]

end Ngon.Six.Seven
