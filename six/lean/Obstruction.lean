import Normalize
import OddCycle
import Chords

/-!
# A lower bound for polygonal dissections with restricted rotation orders

These theorems start at RegularDissection.Dissects. Only direct relative
motions are tested, and their translations do not enter the period test.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree

variable {ι : Type*} [Fintype ι] {P : Set Plane} {f : ι → Motion} {n q : ℕ}

/-- If the relative rotations have orders dividing q, with q coprime to n,
at least φ(n) copies are necessary. An odd divisor greater than one raises
this to φ(n)+1. -/
theorem lower_bound (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hk : 3 ≤ Fintype.card ι) (hq : 0 < q) (hg : Nat.Coprime q n)
    (hf : Period f q) :
    Nat.totient n ≤ Fintype.card ι ∧
    (∀ k m : ℕ, n = k * m → Odd m → 1 < m → Nat.totient n < Fintype.card ι) := by
  have hn' : 0 < n := by omega
  let : NeZero q := ⟨hq.ne'⟩
  let : Countable (base q) := small_base hq
  let : Fintype (Spin q) := Fintype.ofFinite _
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨Q,hQ,ht,hT⟩ := transfer h hn' u
  obtain ⟨c,D,hc,ha,hb,he⟩ := representation hf n hq u
  simp_rw [he] at hT
  have sol := view_solution (by omega) hq hg hc ha ht hQ hT
  have hr := root_primitive hn'
  have hm := clear_minor hn hr
  have hi := base_indep hn' hq hg
  refine ⟨needs_more sol hc hm hk hb (fun _ => hit_bit _ _) hi, ?_⟩
  intro k m heq ho hlt
  have hpos : 0 < k := by
    by_contra! hl
    rw [show k = 0 by omega, zero_mul] at heq
    omega
  exact needs_extra sol hc hm hk hb (fun _ => hit_bit _ _) hi hr heq hpos ho hlt

/-- On a prime-sided polygon, any common period for fewer than p
pieces (at least three) is a multiple of p. This is conditional on
the placements admitting a finite period. -/
theorem prime_period (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : n.Prime) (hk : 3 ≤ Fintype.card ι)
    (hlt : Fintype.card ι < n) (hq : 0 < q) (hf : Period f q) : n ∣ q := by
  by_contra hnq
  have hg := (hp.coprime_iff_not_dvd.mpr hnq).symm
  have he := (lower_bound h hn hk hq hg hf).2 1 n (one_mul _).symm
    (hp.odd_of_ne_two (by omega)) (by omega)
  rw [Nat.totient_prime hp] at he
  omega

theorem heptagon (h : RegularDissection.Dissects (OddFour.polygon 7) P f)
    (hk : 3 ≤ Fintype.card ι) (hk' : Fintype.card ι ≤ 6)
    (hq : 0 < q) (hf : Period f q) : 7 ∣ q := by
  exact prime_period h (by decide) (by decide) hk (by omega) hq hf

theorem tetradecagon (h : RegularDissection.Dissects (OddFour.polygon 14) P f)
    (hk : 3 ≤ Fintype.card ι) (hk' : Fintype.card ι ≤ 6)
    (hq : Odd q) (hf : Period f q) : 7 ∣ q := by
  by_contra hq'
  have hg' : q.Coprime 7 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hq').symm
  have hg : q.Coprime 14 := Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hq) hg'
  have hlt := (lower_bound h (by decide) hk hq.pos hg hf).2 2 7 rfl (by decide) (by decide)
  have ht : Nat.totient 14 = 6 := by
    rw [show 14 = 2 * 7 from rfl, Nat.totient_mul (by decide),
      Nat.totient_prime (by decide : Nat.Prime 2), Nat.totient_prime (by decide : Nat.Prime 7)]
  omega

/-- Any proposed period relatively prime to seven misses a direct relative
motion, including when the rotation group is infinite. -/
theorem six_seven {f : Fin 6 → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon 7) P f)
    (hq : 0 < q) (hg : ¬ 7 ∣ q) :
    ∃ (i j : Fin 6) (t a : ℂ), (∀ z, coords (f j z) = t + a * coords (f i z)) ∧ a^q ≠ 1 := by
  by_contra! hno
  exact hg (heptagon h (by decide) (by decide) hq hno)

end Ngon.Six.Views
