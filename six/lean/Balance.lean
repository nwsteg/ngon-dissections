import CountViews
import ViewHits
import Normalize

/-!
# A necessary condition at a prime-power rotation period

Let p be prime. If the period is a power of p and 3 ≤ k < p,
the placements split equally according to orientation relative to
any fixed placement. The polygon may have any number of sides ≥ 5.
-/
noncomputable section
namespace Ngon.Six.Views.Balance
open RegThree Module Finset
open scoped Classical
variable {Y I G : Type*} [Fintype I] [CommGroup G]
variable {p n q e : ℕ} {K : Subfield ℂ} {R : Kernel.Rot K G} {c : ℂ} {D : Plan G I}


theorem force [Fintype (Spin q)] (hq : 0 < q) (he : q = p^e) (hp : p.Prime)
    (hn : 5 ≤ n) (ha : aligned q n c) (hk : 3 ≤ Fintype.card I) (hl : Fintype.card I < p)
    {A : Plan (Spin q) I} (h : ∃ F : ℕ → Bool × Spin q → Mass, ∀ j y,
      op (moves (rotations hq) c A) (F j) y =
        row n (root n) 0 j (facing (rotations hq) c y)) :
    count A false = count A true := by
  have ht : Solves (moves (rotations hq) c A) (root n) (targetHits hq n c)
      (fun y => hit n (-(facing (rotations hq) c y)) 0) := by
    obtain ⟨F,hF⟩ := h
    refine ⟨F,fun j => ?_⟩
    funext y
    rw [hF,row,mul_zero]
    rfl
  have hg : (Fintype.card I).Coprime q := by
    rw [he]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hl)).symm.pow_right _
  have hd := singular ht (clear_minor hn (root_primitive (by omega))) (indivisible hq ha hk hg)
  obtain ⟨a,ha',hgen⟩ := generator hq
  exact equal hp (by rw [← he]; exact ha' : a^(p^e) = 1) hgen (by omega) hl hd

/-- Directness is a test on the actual relative motion. -/
def Direct (f : I → Motion) (u i : I) :=
  ∃ t a : ℂ, ∀ z, coords (f i z) = t + a * coords (f u z)

def Split (f : I → Motion) :=
  ∀ u, 2 * (univ.filter (Direct f u)).card = Fintype.card I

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

theorem half {f : I → Motion} {u : I} (hc : ‖c‖ = 1)
    (he : ∀ i, ⇑(adjusted f u i) = place R c D i) (ht : count D false = count D true) :
    2 * (univ.filter (Direct f u)).card = Fintype.card I := by
  have hh : univ.filter (Direct f u) = univ.filter (fun i => D.rev i = false) := by
    exact filter_congr fun i _ => detect hc he i
  rw [hh]
  change 2 * count D false = _
  rw [two_mul,← count_add D,ht]

theorem Split.even {f : I → Motion} (h : Split f) (hk : 0 < Fintype.card I) :
    Even (Fintype.card I) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hk
  exact ⟨_,by rw [← two_mul]; exact (h u).symm⟩

theorem orientations {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I) (hl : Fintype.card I < p)
    (hf : Period f (p^e)) : Split f := by
  have hq : 0 < p^e := pow_pos hp.pos _
  let : NeZero (p^e) := ⟨hq.ne'⟩
  let : Fintype (Spin (p^e)) := Fintype.ofFinite _
  intro u
  obtain ⟨Q,hQ,ht,hT⟩ := transfer h (by omega) u
  obtain ⟨c,A,hc,ha,_,he⟩ := representation hf n hq u
  simp_rw [he] at hT
  exact half hc he (force hq rfl hp hn ha hk hl (view_rows hn hc ht hQ hT))

theorem even {P : Set Plane} {f : I → Motion}
    (h : RegularDissection.Dissects (OddFour.polygon n) P f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card I) (hl : Fintype.card I < p)
    (hf : Period f (p^e)) : Even (Fintype.card I) :=
  (orientations h hn hp hk hl hf).even (by omega)

end Ngon.Six.Views.Balance
