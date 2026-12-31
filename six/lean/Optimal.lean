import CentredFill

/-!
# The least possible finite rotation period for six signed copies

There is no size or coprimality restriction on the tested common
period q. For a prime p at least seven, an exact period p witness
simultaneously works for p and 2p with different patterns. The lower
bound quantifies over all six-tuples, with no restriction on centres,
axes, or the number of reflected copies.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree
open Transport (Order Supports)
open Transport.Tight (Data tiny_sixth)

variable {n p q : ℕ}

def AtPeriod (n q : ℕ) :=
  ∃ (g : Slots → Iso) (f : ℂ → ℤ), Common g q ∧ SignedCount n g f

def PairAtPeriod (n q : ℕ) :=
  ∃ (g : Slots → Iso) (f r : ℂ → ℤ), Common g q ∧
    SignedCount n g f ∧ SignedCount (2*n) g r

theorem Common.mult {g : Slots → Iso} (h : Common g n) (hd : n ∣ q) : Common g q := by
  obtain ⟨k,rfl⟩ := hd
  intro i j t a he
  rw [pow_mul,h i j t a he,one_pow]

theorem Admits.at_period (h : Admits n n) (hd : n ∣ q) : AtPeriod n q := by
  obtain ⟨g,f,hg,hf⟩ := h
  exact ⟨g,f,hg.1.mult hd,hf⟩

theorem Together.at_period (h : Together n n) (hd : n ∣ q) : PairAtPeriod n q := by
  obtain ⟨g,f,r,hg,hf,hr⟩ := h
  exact ⟨g,f,r,hg.1.mult hd,hf,hr⟩

theorem AtPeriod.necessary (hn : 7 ≤ p) (hp : p.Prime) (hq : 0 < q)
    (h : AtPeriod p q) : p ∣ q := by
  obtain ⟨g,f,hg,hf⟩ := h
  exact hf.prime (by omega) hp (by rw [slots_card]; decide) (by rw [slots_card]; omega) hq hg

theorem natural_order (hn : 7 ≤ n) (hc : Nat.Coprime 3 n) : Admits n n := by
  have ho : Order n := ⟨by omega,hc⟩
  obtain ⟨b,hb,ht⟩ := tiny_sixth hn ho
  have h : Data n n b := ⟨hn,le_rfl,dvd_refl _,ho,hb⟩
  obtain ⟨f,hf⟩ := h.six (Supports.mult (dvd_refl _)) ht
  exact ⟨_,f,Transport.Tight.exact b ho.pos,hf⟩

theorem natural_pair (hn : 7 ≤ n) (hc : Nat.Coprime 3 n) (ho : Odd n) :
    Together n n := by
  have ha : Order n := ⟨by omega,hc⟩
  obtain ⟨b,hb,ht⟩ := tiny_sixth hn ha
  have h : Data n n b := ⟨hn,le_rfl,dvd_refl _,ha,hb⟩
  have hd : Data (2*n) n b := ⟨hn,by omega,Nat.dvd_mul_left _ _,ha,hb⟩
  obtain ⟨f,hf⟩ := h.six (Supports.mult (dvd_refl _)) ht
  obtain ⟨r,hr⟩ := hd.six (Supports.double ho (dvd_refl _)) ht
  exact ⟨_,f,r,Transport.Tight.exact b ha.pos,hf,hr⟩

theorem prime_pair (hn : 7 ≤ p) (hp : p.Prime) : Together p p :=
  natural_pair hn (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).symm
      (hp.odd_of_ne_two (by omega))

theorem pair_periods (hn : 7 ≤ p) (hp : p.Prime) (hq : 0 < q) :
    PairAtPeriod p q ↔ p ∣ q := by
  refine ⟨?_,(prime_pair hn hp).at_period⟩
  rintro ⟨g,f,_,hg,hf,_⟩
  exact AtPeriod.necessary hn hp hq ⟨g,f,hg,hf⟩

theorem prime_periods (hn : 7 ≤ p) (hp : p.Prime) (hq : 0 < q) :
    AtPeriod p q ↔ p ∣ q := by
  refine ⟨AtPeriod.necessary hn hp hq,fun hd => ?_⟩
  obtain ⟨g,f,_,hg,hf,_⟩ := (pair_periods hn hp hq).mpr hd
  exact ⟨g,f,hg,hf⟩

theorem seven : Admits 7 7 := natural_order (by decide) (by decide)
theorem seven_both : Together 7 7 := prime_pair (by decide) (by decide)
theorem seven_periods (hq : 0 < q) : AtPeriod 7 q ↔ 7 ∣ q :=
  prime_periods (by decide) (by decide) hq
theorem both_periods (hq : 0 < q) : PairAtPeriod 7 q ↔ 7 ∣ q :=
  pair_periods (by decide) (by decide) hq

end Ngon.Six.Views
