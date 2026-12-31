import SignedSix

/-!
# Explicit orders for the confined signed cover

The sufficient order bound is uniform in the number of sides. All
motions and the height work for both members of an odd/double pair.
-/
noncomputable section
namespace Ngon.Six.Transport

variable {n q : ℕ}

theorem small_order (hq : 16800 ≤ q) : Small (angle q) := by
  have hr : (16800 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := by linarith
  have ha : angle q ≤ 3/8000 := by
    rw [angle,div_le_iff₀ hp]
    linarith [Real.pi_lt_d2]
  exact ⟨div_pos (by positivity) hp,by linarith,by unfold stride depth; linarith⟩

theorem explicit_family (hn : 7 ≤ n) :
    ∃ b, Allowed b ∧ ∀ q : ℕ, 16800 ≤ q → Nat.Coprime 3 q → n ∣ q →
      SignedSix n b (angle q) := by
  obtain ⟨b,hb,h⟩ := signed_family hn
  exact ⟨b,hb,fun q hq hc hd =>
    h q ⟨by omega,hc⟩ (small_order hq) (Supports.mult hd)⟩

theorem explicit_pair (hn : 7 ≤ n) (ho : Odd n) :
    ∃ b, Allowed b ∧ ∀ q : ℕ, 16800 ≤ q → Nat.Coprime 3 q → n ∣ q →
      SignedSix n b (angle q) ∧ SignedSix (2*n) b (angle q) := by
  obtain ⟨b,hb,h⟩ := signed_pair hn ho
  exact ⟨b,hb,fun q hq hc hd => h q ⟨by omega,hc⟩ (small_order hq) hd⟩

theorem seven_fourteen :
    ∃ b, Allowed b ∧ ∀ k : ℕ, 5 ≤ k →
      SignedSix 7 b (angle (7^k)) ∧ SignedSix 14 b (angle (7^k)) := by
  obtain ⟨b,hb,h⟩ := explicit_pair (n := 7) (by decide) (by decide)
  refine ⟨b,hb,?_⟩
  intro k hk
  have he : 16800 ≤ 7^k := le_trans (by decide : 16800 ≤ 7^5)
    (Nat.pow_le_pow_right (by decide) hk)
  exact h _ he ((show Nat.Coprime 3 7 by decide).pow_right k)
    (dvd_pow_self 7 (by omega))

end Ngon.Six.Transport
