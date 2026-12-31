import BandFill
import PrimePacking

/-!
# Sharp common periods and simultaneous approximations for all even counts

For prime p and 4 ≤ 2r < p, use the same 2r placements on the p-gon
and the 2p-gon. Each target admits an exact signed cover and an ordinary
packing of any prescribed quality below one. The placements are chosen
after the accuracy and before the two targets and the model are chosen.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)

open Many (Index Least Packing)
open Views (Common SignedCount)
open Seven (area)

variable {p n q r : ℕ} {δ ε : ℝ}

theorem seed_pos (hn : 5 ≤ n) : 0 < seed n := by
  obtain ⟨ha,hb⟩ := angle_bound hn
  have hi : (root n ^ 2).im = Real.sin (2 * angle n) := by
    rw [OddFour.root_pow,exp_ofReal_mul_I_im,angle]
    push_cast
    ring_nf
  rw [seed,hi,alpha_eq]
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem height (ho : Order n) (hn : 5 ≤ n) (hr : 2 ≤ r) (hd : 0 < δ) :
    ∃ b : ℝ, tiny b ∧ 2*b ≤ slope n / 10 ∧ b < δ ∧ Shift b (angle n) (1/(4*r)) := by
  let c := min δ (min (1/1000) (slope n / 20))
  have hs := seed_pos hn
  have ha := slope_positive hn
  have hc : 0 < c := lt_min hd (lt_min (by norm_num) (by positivity))
  have hr' : (0:ℝ) < 4*r := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(4*(r:ℝ)*seed n*c))
  have h₁ := (div_lt_iff₀ (by positivity : 0 < 4*(r:ℝ)*seed n*c)).mp hm
  have h₂ : (0:ℝ) < m := (by positivity : 0 < 1/(4*(r:ℝ)*seed n*c)).trans hm
  let b := 1 / (4*(r:ℝ)*(m:ℝ)*seed n)
  have hb : 0 < b := by unfold b; positivity
  have h₃ : b < c := by
    apply (div_lt_iff₀ (by positivity : 0 < 4*(r:ℝ)*(m:ℝ)*seed n)).mpr
    convert h₁ using 1
    ring
  obtain ⟨hδ,h₄⟩ := lt_min_iff.mp h₃
  obtain ⟨ht,hu⟩ := lt_min_iff.mp h₄
  have he : (m:ℝ) * (seed n*b) = 1/(4*r) := by
    unfold b
    field_simp
  have h := (Shift.base b ho (Supports.mult (dvd_refl n)) ho.pos).nat m
  rw [nsmul_eq_mul,← ofReal_natCast,← ofReal_mul,he] at h
  exact ⟨b,⟨hb,ht.le⟩,by linarith,hδ,by simpa using h⟩

def joint (p r : ℕ) (ε : ℝ) (g : Index r → Iso) :=
  ∃ (f h : ℂ → ℤ) (U V : Set ℂ), SignedCount p g f ∧ SignedCount (2*p) g h ∧
    Packing g (body p) U ∧ (1-ε) * area (body p) < 2*r*area U ∧
    Packing g (body (2*p)) V ∧ (1-ε) * area (body (2*p)) < 2*r*area V

theorem simultaneous (hp : p.Prime) (hr : 2 ≤ r) (hk : 2*r < p) (he : 0 < ε) :
    ∃ g : Index r → Iso, Fintype.card (Index r) = 2*r ∧ Least g p ∧ joint p r ε g := by
  have hn : 5 ≤ p := by omega
  have ho : Order p := ⟨hp.pos,(hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).symm⟩
  have hc : r.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (show 0 < r by omega) (by omega))).symm
  obtain ⟨δ,hd,h⟩ := Many.prime_copies hp hr hk he
  obtain ⟨b,hb,hs,ht,hv⟩ := height ho hn hr hd
  have h₁ : Setup p p r b := ⟨hr,hk,le_rfl,dvd_refl _,ho,hc,hb,hs⟩
  have h₂ : Setup (2*p) p r b := ⟨hr,hk,by omega,Nat.dvd_mul_left _ _,ho,hc,hb,hs⟩
  obtain ⟨f,hf⟩ := h₁.signed (Supports.mult (dvd_refl _)) hv
  obtain ⟨w,hw⟩ := h₂.signed (Supports.double (hp.odd_of_ne_two (by omega)) (dvd_refl _)) hv
  have ha : conj ((b:ℂ)*I) ≠ (b:ℂ)*I := by
    intro hh
    have hh' := congrArg Complex.im hh
    simp only [conj_im,mul_im,I_re,I_im,ofReal_re,ofReal_im] at hh'
    linarith [hb.1]
  have hh : ‖(b:ℂ)*I‖ < δ := by
    rwa [norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg hb.1.le]
  obtain ⟨hl,⟨U,hU,hu⟩,V,hV,hv⟩ := h _ ha hh
  exact ⟨_,by simp [Index],hl,f,w,U,V,hf,hw,hU,hu,hV,hv⟩

def admitted (p r q : ℕ) :=
  ∃ (g : Index r → Iso) (f : ℂ → ℤ), Common g q ∧ SignedCount p g f

theorem prime_periods (hp : p.Prime) (hr : 2 ≤ r) (hk : 2*r < p) (hq : 0 < q) :
    admitted p r q ↔ p ∣ q := by
  constructor
  · rintro ⟨g,f,hg,hf⟩
    have hm : Fintype.card (Index r) = 2*r := by simp [Index]
    exact hf.prime (by omega) hp (by omega) (by omega) hq hg
  · rintro ⟨l,rfl⟩
    obtain ⟨g,_,hg,f,_,_,_,hf,_⟩ := simultaneous hp hr hk (by norm_num : (0:ℝ) < 1)
    refine ⟨g,f,?_,hf⟩
    intro i j t a he
    rw [pow_mul,hg.1 i j t a he,one_pow]

end Ngon.Six.Bands
