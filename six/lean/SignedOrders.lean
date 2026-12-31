import SixMotions

/-!
# A sharp period test for six signed copies of a prime-sided polygon

At every order in the stated range, divisibility is both necessary and
sufficient. The sufficient motions also cover the doubled polygon with
a second prototype. We make no positivity assumption on either prototype.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree

def ExactPeriod (g : Slots → Iso) (q : ℕ) :=
  Common g q ∧ ∀ k, Common g k → q ∣ k

def Admits (n q : ℕ) :=
  ∃ (g : Slots → Iso) (f : ℂ → ℤ), ExactPeriod g q ∧ SignedCount n g f

def Together (n q : ℕ) :=
  ∃ (g : Slots → Iso) (f r : ℂ → ℤ), ExactPeriod g q ∧
    SignedCount n g f ∧ SignedCount (2*n) g r

variable {n q : ℕ}

theorem exact_motions (b : ℝ) (hq : 0 < q) :
    ExactPeriod (motions b (Transport.angle q)) q :=
  ⟨period_of_motions b hq,fun _ => least_period b hq⟩

theorem admissible (hn : 7 ≤ n) (hq : 16800 ≤ q) (hc : Nat.Coprime 3 q) (hd : n ∣ q) :
    Admits n q := by
  obtain ⟨b,_,h⟩ := Transport.explicit_family hn
  obtain ⟨f,hf⟩ := placed (h q hq hc hd)
  exact ⟨_,f,exact_motions b (by omega),hf⟩

theorem both (hn : 7 ≤ n) (ho : Odd n) (hq : 16800 ≤ q) (hc : Nat.Coprime 3 q)
    (hd : n ∣ q) : Together n q := by
  obtain ⟨b,_,h⟩ := Transport.explicit_pair hn ho
  obtain ⟨h₁,h₂⟩ := h q hq hc hd
  obtain ⟨f,hf⟩ := placed h₁
  obtain ⟨r,hr⟩ := placed h₂
  exact ⟨_,f,r,exact_motions b (by omega),hf,hr⟩

theorem slots_card : Fintype.card Slots = 6 := by simp [Slots]

theorem Admits.necessary (hn : 7 ≤ n) (hp : n.Prime) (hq : 0 < q)
    (h : Admits n q) : n ∣ q := by
  obtain ⟨g,f,hg,hf⟩ := h
  exact hf.prime (by omega) hp (by rw [slots_card]; decide) (by rw [slots_card]; omega) hq hg.1

theorem signed_orders (hn : 7 ≤ n) (hp : n.Prime) (hq : 16800 ≤ q)
    (hc : Nat.Coprime 3 q) : Admits n q ↔ n ∣ q :=
  ⟨Admits.necessary hn hp (by omega),admissible hn hq hc⟩

theorem simultaneous_orders (hn : 7 ≤ n) (hp : n.Prime) (hq : 16800 ≤ q)
    (hc : Nat.Coprime 3 q) : Together n q ↔ n ∣ q := by
  refine ⟨?_,both hn (hp.odd_of_ne_two (by omega)) hq hc⟩
  rintro ⟨g,f,_,hg,hf,_⟩
  exact (signed_orders hn hp hq hc).mp ⟨g,f,hg,hf⟩

theorem seven_exact (hq : 16800 ≤ q) (hc : Nat.Coprime 3 q) :
    Admits 7 q ↔ 7 ∣ q :=
  signed_orders (by decide) (by decide) hq hc

theorem seven_fourteen_exact (hq : 16800 ≤ q) (hc : Nat.Coprime 3 q) :
    Together 7 q ↔ 7 ∣ q :=
  simultaneous_orders (by decide) (by decide) hq hc

end Ngon.Six.Views
