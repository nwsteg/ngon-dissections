import CountViews
import ViewHits
import Normalize

/-!
# A necessary condition at a prime-power rotation period

At a p-power period, if p does not divide the number k ≥ 3 of
placements, their orientation counts agree modulo p. There is no
upper bound on k. This forces equality for k < p, and for all even
k < 2p. The polygon may have any number of sides ≥ 5.
-/
noncomputable section
namespace Ngon.Six.Views.Balance
open RegThree Module Finset
open scoped Classical
variable {Y I G : Type*} [Fintype I] [CommGroup G]
variable {p n q e : ℕ} {K : Subfield ℂ} {R : Kernel.Rot K G} {c : ℂ} {D : Plan G I}


theorem force_mod [Fintype (Spin q)] (hq : 0 < q) (he : q = p^e) (hp : p.Prime)
    (hn : 5 ≤ n) (ha : aligned q n c) (hk : 3 ≤ Fintype.card I) (hl : ¬p ∣ Fintype.card I)
    {A : Plan (Spin q) I} (h : ∃ F : ℕ → Bool × Spin q → Mass, ∀ j y,
      op (moves (rotations hq) c A) (F j) y =
        row n (root n) 0 j (facing (rotations hq) c y)) :
    count A false ≡ count A true [MOD p] := by
  have ht : Solves (moves (rotations hq) c A) (root n) (targetHits hq n c)
      (fun y => hit n (-(facing (rotations hq) c y)) 0) := by
    obtain ⟨F,hF⟩ := h
    refine ⟨F,fun j => ?_⟩
    funext y
    rw [hF,row,mul_zero]
    rfl
  have hg : (Fintype.card I).Coprime q := by
    rw [he]
    exact (hp.coprime_iff_not_dvd.mpr hl).symm.pow_right _
  have hd := singular ht (clear_minor hn (root_primitive (by omega))) (indivisible hq ha hk hg)
  obtain ⟨a,ha',hgen⟩ := generator hq
  obtain ⟨F,hF,h₁,h₂⟩ := invariant hp (by rw [← he]; exact ha' : a^(p^e) = 1) hgen hd
  exact (ZMod.natCast_eq_natCast_iff ..).mp (alternative hp hl hF h₁ h₂)

/-- Directness is a test on the actual relative motion. -/
def Direct (f : I → Motion) (u i : I) :=
  ∃ t a : ℂ, ∀ z, coords (f i z) = t + a * coords (f u z)

def Split (f : I → Motion) :=
  ∀ u, 2 * (univ.filter (Direct f u)).card = Fintype.card I

/-- Twice the number of placements direct relative to u is the total modulo p.
This says that the two counts agree modulo p. -/
def Residue (f : I → Motion) (p : ℕ) :=
  ∀ u, 2 * (univ.filter (Direct f u)).card ≡ Fintype.card I [MOD p]

omit [Fintype I] in
theorem detect {f : I → Motion} {u : I} (hc : ‖c‖ = 1)
    (he : ∀ i, ⇑(adjusted f u i) = place R c D i) (i : I) :
    Direct f u i ↔ D.rev i = false := by
  constructor
  · rintro ⟨t,a,ha⟩
    have ha' (z : ℂ) : place R c D i z = t + a * z := by
      rw [← he]
      have hh (w : ℂ) : converted f i w = t + a * converted f u w := ha (coords.symm w)
      rw [adjusted,IsometryEquiv.trans_apply,hh,IsometryEquiv.apply_symm_apply]
    cases hs : D.rev i
    · rfl
    exfalso
    have hh := ha' Complex.I
    have h₁ := ha' 1
    have h₀ := ha' 0
    simp only [place,firstFlip,hs,ite_true,map_add,map_mul,Complex.conj_I,
      mul_one,mul_zero,add_zero] at h₀ h₁ hh
    have hc' : c ≠ 0 := by intro e; simp [e] at hc
    have hz : (2:ℂ)*Complex.I*c*starRingEnd ℂ (R.val (D.A i)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc')
        ((map_ne_zero _).mpr (R.ne _))
    apply hz
    linear_combination -hh + Complex.I*h₁ + (1-Complex.I)*h₀
  intro hr
  refine ⟨D.b i,R.val (D.A i),fun z => ?_⟩
  have hh := congrFun (he i) (converted f u (coords z))
  rw [adjusted,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply,place,firstFlip,hr] at hh
  simpa only [converted,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply,
    Bool.false_eq_true,ite_false] using hh

theorem twice {f : I → Motion} {u : I} (hc : ‖c‖ = 1)
    (he : ∀ i, ⇑(adjusted f u i) = place R c D i) (ht : count D false ≡ count D true [MOD p]) :
    2 * (univ.filter (Direct f u)).card ≡ Fintype.card I [MOD p] := by
  have hh : univ.filter (Direct f u) = univ.filter (fun i => D.rev i = false) := by
    exact filter_congr fun i _ => detect hc he i
  rw [hh]
  change 2 * count D false ≡ Fintype.card I [MOD p]
  rw [two_mul,← count_add D]
  exact Nat.ModEq.add_left _ ht

theorem Residue.small {f : I → Motion} (h : Residue f p) (hl : Fintype.card I < p) :
    Split f := by
  intro u
  have he := card_filter_le univ (Direct f u)
  rw [card_univ] at he
  exact (h u).eq_of_abs_lt (abs_lt.mpr (by constructor <;> omega))

theorem Residue.lift_even {f : I → Motion} (h : Residue f p) (ho : Odd p)
    (he : Even (Fintype.card I)) : Residue f (2*p) := by
  intro u
  apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho)).mp
  exact ⟨(dvd_mul_right 2 _).modEq_zero_nat.trans
    (even_iff_two_dvd.mp he).zero_modEq_nat,h u⟩

theorem Residue.dyadic {f : I → Motion} (h : Residue f 2) (u : I) :
    2 ∣ Fintype.card I :=
  Nat.modEq_zero_iff_dvd.mp ((h u).symm.trans (dvd_mul_right 2 _).modEq_zero_nat)

theorem Residue.direct {f : I → Motion} (h : Residue f p) {u : I}
    (hu : ∀ i, Direct f u i) : p ∣ Fintype.card I := by
  have ha := h u
  rw [filter_true_of_mem (fun i _ => hu i),card_univ,two_mul] at ha
  exact Nat.add_modEq_right_iff.mp ha

theorem Split.even {f : I → Motion} (h : Split f) (hk : 0 < Fintype.card I) :
    Even (Fintype.card I) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hk
  exact ⟨_,by rw [← two_mul]; exact (h u).symm⟩

theorem orientations_mod {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I) (hl : ¬p ∣ Fintype.card I)
    (hf : Period f (p^e)) : Residue f p := by
  have hq : 0 < p^e := pow_pos hp.pos _
  let : NeZero (p^e) := ⟨hq.ne'⟩
  let : Fintype (Spin (p^e)) := Fintype.ofFinite _
  intro u
  obtain ⟨Q,hQ,ht,hT⟩ := transfer h (by omega) u
  obtain ⟨c,A,hc,ha,_,he⟩ := representation hf n hq u
  simp_rw [he] at hT
  exact twice hc he (force_mod hq rfl hp hn ha hk hl (view_rows hn hc ht hQ hT))

theorem orientations {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I) (hl : Fintype.card I < p)
    (hf : Period f (p^e)) : Split f :=
  (orientations_mod h hn hp hk (Nat.not_dvd_of_pos_of_lt (by omega) hl) hf).small hl

/-- Even counts stay balanced up to, but excluding, twice the prime. -/
theorem orientations_even {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I) (hl : Fintype.card I < 2*p)
    (he : Even (Fintype.card I)) (hf : Period f (p^e)) : Split f := by
  have ho := hp.odd_of_ne_two (by obtain ⟨r,hr⟩ := he; omega)
  have hd : ¬p ∣ Fintype.card I := by
    obtain ⟨r,hr⟩ := he
    rw [hr,← two_mul]
    intro hd
    have h₀ := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd
    have := Nat.le_of_dvd (show 0 < r by omega) h₀
    omega
  exact ((orientations_mod h hn hp hk hd hf).lift_even ho he).small hl

/-- A grid of 2^e angular steps rules out every odd count of at least three. -/
theorem dyadic_even {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hk : 3 ≤ Fintype.card I) (hf : Period f (2^e)) :
    Even (Fintype.card I) := by
  rw [even_iff_two_dvd]
  by_contra hd
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  exact hd ((orientations_mod h hn Nat.prime_two hk hd hf).dyadic u)

/-- If every placement is direct relative to one chosen placement, the
prime divides the number of pieces. There is no upper bound on that count. -/
theorem direct_dvd {P : Set Plane} {f : I → Motion} {u : I}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I)
    (hf : Period f (p^e)) (hu : ∀ i, Direct f u i) : p ∣ Fintype.card I := by
  by_contra hd
  exact hd ((orientations_mod h hn hp hk hd hf).direct hu)

theorem even {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I) (hl : Fintype.card I < p)
    (hf : Period f (p^e)) : Even (Fintype.card I) :=
  (orientations h hn hp hk hl hf).even (by omega)

end Ngon.Six.Views.Balance
