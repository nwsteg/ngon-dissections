import ManyApprox

/-!
# Simultaneous positive approximation for every even count below a prime

If 4 ≤ 2r < p and p is prime, angle 2π/p suffices. One set of
2r motions works on both the p-gon and the 2p-gon. The prototype
is allowed to depend on the target.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory
open RegThree (Iso Region)
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)
open Views (mirror revolve)
open Transport (circle primitive)

open Pentagon (complexToPlane)

variable {n N p r : ℕ} {ε : ℝ}

theorem polygon_host (hn : 0 < n) (hN : 3 ≤ N) (hd : n ∣ N) : Host n (body N) := by
  have hu : Patch (body N) :=
    ⟨RegularDissection.polygon_rule hN,fun _ hz => OddFour.body_size hz⟩
  have hc : IsClosed (body N) :=
    (OddFour.polygon_closed N).preimage complexToPlane.continuous
  have hi : (interior (body N)).Nonempty := by
    have he : interior (body N) =
        complexToPlane ⁻¹' interior (OddFour.polygon N) :=
      (complexToPlane.toHomeomorph.preimage_interior _).symm
    rw [he]
    obtain ⟨y,hy⟩ := OddFour.polygon_interior_nonempty hN
    exact ⟨complexToPlane.symm y,by rwa [mem_preimage,complexToPlane.apply_symm_apply]⟩
  refine ⟨hu,OddFour.body_convex _,hc,?_,?_⟩
  · rw [← interior_size hu.cut hu.finite]
    exact Seven.area_pos isOpen_interior hi
      ((measure_mono interior_subset).trans_lt (lt_top_iff_ne_top.mpr hu.finite)).ne
  rintro ⟨s,i⟩ _ ⟨x,hx,rfl⟩
  have hh : (root n ^ i.val)^N = 1 := by
    obtain ⟨l,rfl⟩ := hd
    rw [← pow_mul,Nat.mul_comm i.val (n*l),pow_mul,pow_mul,(primitive hn).pow_eq_one,
      one_pow,one_pow]
  have ht := Transport.Tight.root_symmetry (by omega : 0 < N) hh hx
  rw [tile_at]
  split
  · exact OddFour.conj_mem_body.mpr ht
  exact ht

theorem Range.prime (hp : p.Prime) (hr : 2 ≤ r) (hk : 2*r < p) : Range p r :=
  ⟨hp.one_lt,hr,by rw [Nat.totient_prime hp]; omega⟩

theorem together (hc : Range n r) (hn : 3 ≤ n) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, conj a ≠ a → ‖a‖ < δ →
      Least (place n r a) n ∧ Fits n r (body n) a ε ∧ Fits n r (body (2*n)) a ε := by
  obtain ⟨s,hs,h₁⟩ := (polygon_host hc.pos hn (dvd_refl _)).near hc he
  obtain ⟨t,ht,h₂⟩ := (polygon_host hc.pos (by omega : 3 ≤ 2*n) (Nat.dvd_mul_left _ _)).near hc he
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro a ha hh
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hh
  exact ⟨(h₁ a ha hl).1,(h₁ a ha hl).2,(h₂ a ha hr).2⟩

theorem prime_copies (hp : p.Prime) (hr : 2 ≤ r) (hk : 2*r < p) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, conj a ≠ a → ‖a‖ < δ →
      Least (place p r a) p ∧ Fits p r (body p) a ε ∧ Fits p r (body (2*p)) a ε :=
  together (Range.prime hp hr hk) (by omega) he

theorem prime_positive (hp : p.Prime) (hr : 2 ≤ r) (hk : 2*r < p) (he : 0 < ε) :
    ∃ (g : Index r → Iso) (U V : Set ℂ), Fintype.card (Index r) = 2*r ∧ Least g p ∧
      Packing g (body p) U ∧ (1-ε) * area (body p) < 2*r*area U ∧
      Packing g (body (2*p)) V ∧ (1-ε) * area (body (2*p)) < 2*r*area V := by
  obtain ⟨δ,hδ,h⟩ := prime_copies hp hr hk he
  let a := (↑(δ/2:ℝ):ℂ)*I
  have ha : conj a ≠ a := by
    intro hh
    have hw := congrArg Complex.im hh
    simp only [conj_im,a,mul_im,I_re,I_im,ofReal_re,ofReal_im] at hw
    linarith
  have hh : ‖a‖ < δ := by
    rw [show a = (↑(δ/2:ℝ):ℂ)*I from rfl,norm_mul,norm_I,mul_one,norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨hh',⟨U,hU,hu⟩,V,hV,hv⟩ := h a ha hh
  exact ⟨_,U,V,by simp [Index],hh',hU,hu,hV,hv⟩

end Ngon.Six.Many
