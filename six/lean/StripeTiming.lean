import StripeLabels

/-!
# One affine clock controls every accumulated translation

For H packets the j successive translations start at tick i+1.
Only ticks 1 through 2r−3 can occur. Tune each to error less
than 1/r, so every packet stays within one unit of its label.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical

variable {n r L : ℕ} {D v x : ℂ}

def tick (D v : ℂ) (h : ℕ) : ℂ := D⁻¹^(h+1) * v

def travel (D v : ℂ) (i j : ℕ) := ∑ k ∈ Finset.range j, tick D v (i+k)

def shift (r : ℕ) (D v : ℂ) (i j : ℕ) := if cross r i then travel D v i j else 0

def phase (x z : ℂ) := (z*x).re

theorem phase_add (x y z : ℂ) : phase x (y+z) = phase x y + phase x z := by
  rw [phase,phase,phase,add_mul,add_re]

structure Tuned (n r L : ℕ) (D v x : ℂ) : Prop where
  precision : ∀ i : ℕ, i < 2*r-3 → ∃ m : ℤ,
    |phase x (tick D v i) - target n r L i - (r:ℝ)*L*m| < 1/(r:ℝ)

theorem tune (hn : 0 < n) (hr : 2 ≤ r) (hl : 2 < L) (hm : 2*r-3 ≤ n.totient)
    (hd : IsPrimitiveRoot D n) (hv : v ≠ 0) : ∃ x, Tuned n r L D v x := by
  have hp : 0 < r := by omega
  have hp' : 0 < L := by omega
  obtain ⟨x,hx⟩ := Frequencies.tune hn hd hm hv (fun j => target n r L j.val)
    (by positivity : (0:ℝ) < r*L) (by positivity : (0:ℝ) < 1/r)
  exact ⟨x,⟨fun i hi => hx ⟨i,hi⟩⟩⟩

theorem Tuned.accumulate (h : Tuned n r L D v x) {i j : ℕ}
    (hi : cross r i) (hj : j < r) :
    ∃ m : ℤ, |phase x (travel D v i j) - L*(jump n r i j:ℝ) - (r:ℝ)*L*m| ≤ (j:ℝ)/r := by
  induction j with
  | zero =>
    exact ⟨0,by simp [travel,phase,jump_zero]⟩
  | succ j ih =>
    obtain ⟨m,hm⟩ := ih (by omega)
    obtain ⟨l,hl⟩ := h.precision (i+j) (by unfold cross at hi; omega)
    refine ⟨m+l,?_⟩
    have he : travel D v i (j+1) = travel D v i j + tick D v (i+j) :=
      Finset.sum_range_succ _ _
    rw [he,phase_add,update _ _ hi,Int.cast_add,Nat.cast_add,Nat.cast_one,add_div]
    exact abs_le.mpr (by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hm
      obtain ⟨h₃,h₄⟩ := abs_lt.mp hl
      constructor <;> linarith)

theorem Tuned.shifted (h : Tuned n r L D v x) (i : Fin n) (j : Fin r) :
    ∃ m : ℤ, |phase x (shift r D v i.val j.val) - L*(jump n r i.val j.val:ℝ) -
      (r:ℝ)*L*m| < 1 := by
  rw [shift]
  split
  next hi =>
    obtain ⟨m,hm⟩ := h.accumulate hi j.isLt
    exact ⟨m,hm.trans_lt ((div_lt_one (by exact_mod_cast (Nat.zero_lt_of_lt j.isLt))).mpr
      (by exact_mod_cast j.isLt))⟩
  next hi => exact ⟨0,by simp [phase,no_jump _ hi]⟩

end Ngon.Six.Many
