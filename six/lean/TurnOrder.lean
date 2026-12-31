import Routes
import Inradius

/-!
# Arithmetic of the rotation order

The three-step turn generates the one-step turn when the order is
coprime to three. For translations, multiplication by a minus sign is
always available.
-/
noncomputable section
namespace Ngon.Six.Transport
open Complex
open OddFour (root)
open scoped ComplexConjugate

def angle (q : ℕ) := 2 * Real.pi / q

def Supports (n q : ℕ) := ∀ z : ℂ, z^n = 1 → z^q = 1 ∨ (-z)^q = 1

structure Order (q : ℕ) : Prop where
  pos : 0 < q
  unit : Nat.Coprime 3 q

variable {q n : ℕ} {b : ℝ} {x z : ℂ}

theorem root_circle (q : ℕ) : root q = circle (angle q) := by
  rw [OddFour.root,circle,angle]
  push_cast
  ring_nf

theorem primitive (hq : 0 < q) : IsPrimitiveRoot (root q) q :=
  Complex.isPrimitiveRoot_exp _ hq.ne'

theorem Order.gen (hq : Order q) : IsPrimitiveRoot (E (angle q)) q := by
  have he : root q ^ 3 = E (angle q) := by
    rw [OddFour.root_pow,E,circle,angle]
    push_cast
    ring_nf
  rw [← he]
  exact (primitive hq.pos).pow_of_coprime _ hq.unit

theorem Order.turn (hq : Order q) (hz : z ^ q = 1) :
    ∃ j : ℕ, E (angle q) ^ j = z := by
  let : NeZero q := ⟨hq.pos.ne'⟩
  obtain ⟨j,_,hj⟩ := hq.gen.eq_pow_of_pow_eq_one hz
  exact ⟨j,hj⟩

theorem Supports.mult (h : n ∣ q) : Supports n q := by
  intro z hz
  obtain ⟨k,rfl⟩ := h
  exact .inl (by rw [pow_mul,hz,one_pow])

theorem Supports.double (hn : Odd n) (h : n ∣ q) : Supports (2*n) q := by
  intro z hz
  have he : (z^n)^2 = 1^2 := by rw [← pow_mul,Nat.mul_comm,hz,one_pow]
  obtain ⟨k,rfl⟩ := h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
  · left
    rw [pow_mul,h',one_pow]
  · right
    rw [pow_mul,hn.neg_pow,h',neg_neg,one_pow]

theorem Shift.order (hx : Shift b (angle q) x) (hq : Order q) (hz : z ^ q = 1) :
    Shift b (angle q) (z*x) := by
  obtain ⟨j,rfl⟩ := hq.turn hz
  simpa using hx.rot j

theorem Shift.sign (hx : Shift b (angle q) x) (hq : Order q)
    (hz : z ^ q = 1 ∨ (-z) ^ q = 1) : Shift b (angle q) (z*x) := by
  rcases hz with hz|hz
  · exact hx.order hq hz
  · simpa using (hx.order hq hz).neg

theorem Shift.support (hx : Shift b (angle q) x) (hq : Order q)
    (hs : Supports n q) (hz : z ^ n = 1) : Shift b (angle q) (z*x) :=
  hx.sign hq (hs z hz)

theorem Shift.power (b θ : ℝ) (l : ℕ) :
    Shift b θ ((1-E θ ^ l) * (centre b - centre (-b))) := by
  induction l with
  | zero => rw [pow_zero,sub_self,zero_mul]; exact .zero
  | succ l ih =>
    have hz := ih.add (Shift.one (b := b) (θ := θ) l)
    rw [zpow_natCast,v] at hz
    convert hz using 1
    rw [pow_succ]
    ring

theorem Shift.diff (b : ℝ) (hq : Order q) (hz : z^q = 1) :
    Shift b (angle q) ((1-z) * (centre b - centre (-b))) := by
  obtain ⟨j,rfl⟩ := hq.turn hz
  exact Shift.power _ _ _

theorem Order.single (hq : Order q) (b : ℝ) :
    ∃ j : ℤ, ∀ x : ℂ, Related b (angle q) x (arc (centre b) (angle q) x) j ∧
      E (angle q)^j = circle (angle q) := by
  obtain ⟨i,hi⟩ := hq.turn (primitive hq.pos).pow_eq_one
  rw [root_circle] at hi
  refine ⟨i,fun x => ⟨?_,by simpa using hi⟩⟩
  rw [Related,around,zpow_natCast,hi,arc,sub_self]
  exact .zero

end Ngon.Six.Transport
