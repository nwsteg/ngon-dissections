import PacketMap

/-!
# The finite dihedral action on the centred target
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

variable {n : ℕ}

theorem tile_at (s : Bool) (i : Fin n) (x : ℂ) :
    tile (s,i) x = if s then conj (root n ^ i.val*x) else root n ^ i.val*x := by
  change mirror s (wheel n 0 i.val x) = _
  rw [wheel_central]
  cases s <;> rfl

def base (hn : 0 < n) : Index n := (false,⟨0,hn⟩)

theorem base_at (hn : 0 < n) (x : ℂ) : tile (base hn) x = x := by
  simp [base,tile_at]

theorem tile_faithful {i j : Index n} (h : ∀ z, tile i z = tile j z) : i = j := by
  obtain ⟨s,i⟩ := i
  obtain ⟨b,j⟩ := j
  have h₀ := h 1
  have h₁ := h I
  have hn := Nat.zero_lt_of_lt i.isLt
  have hr := primitive hn
  have hp : root n ^ i.val ≠ 0 := pow_ne_zero _ (hr.ne_zero hn.ne')
  have hi : I ≠ -I := by
    intro he
    have hh := congrArg Complex.im he
    norm_num at hh
  cases s <;> cases b <;> simp [tile_at] at h₀ h₁ ⊢
  · exact Fin.ext (hr.pow_inj i.isLt j.isLt h₀)
  · apply hi
    apply mul_left_cancel₀ hp
    rw [h₁]
    simp only [mul_neg,h₀]
  · apply hi
    apply mul_left_cancel₀ (show root n ^ j.val ≠ 0 from pow_ne_zero _ (hr.ne_zero hn.ne'))
    rw [← h₁]
    simp only [mul_neg,← h₀]
  · have hh := congrArg (starRingEnd ℂ) h₀
    simp only [map_pow,starRingEnd_self_apply] at hh
    exact Fin.ext (hr.pow_inj i.isLt j.isLt hh)

theorem combine_tiles (i j : Index n) :
    ∃ k : Index n, ∀ z, tile i (tile j z) = tile k z := by
  obtain ⟨s,i⟩ := i
  obtain ⟨b,j⟩ := j
  have hn := Nat.zero_lt_of_lt i.isLt
  have hr := primitive hn
  let : NeZero n := ⟨hn.ne'⟩
  cases b
  · have hh : (root n^i.val * root n^j.val)^n = 1 := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm i.val,mul_comm j.val,
        pow_mul,pow_mul,hr.pow_eq_one,one_pow,one_pow,mul_one]
    obtain ⟨k,hk,he⟩ := hr.eq_pow_of_pow_eq_one hh
    refine ⟨(s,⟨k,hk⟩),fun z => ?_⟩
    simp [tile_at,he,← mul_assoc]
  · have hh : (conj (root n^i.val) * root n^j.val)^n = 1 := by
      rw [mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm i.val,mul_comm j.val,
        pow_mul,pow_mul,hr.pow_eq_one,one_pow,one_pow,map_one,mul_one]
    obtain ⟨k,hk,he⟩ := hr.eq_pow_of_pow_eq_one hh
    refine ⟨(!s,⟨k,hk⟩),fun z => ?_⟩
    cases s <;> simp [tile_at,he,← mul_assoc]

theorem inverse_tile (i : Index n) : ∃ j : Index n, ∀ x, tile j x = (tile i).symm x := by
  choose f hf using combine_tiles i
  have h : Function.Injective f := by
    intro j k he
    apply tile_faithful
    intro z
    exact (tile i).injective ((hf j z).trans ((he ▸ hf k z).symm))
  have hn := Nat.zero_lt_of_lt i.2.isLt
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective h (base hn)
  refine ⟨j,fun z => (tile i).injective ?_⟩
  rw [hf,hj,base_at,IsometryEquiv.apply_symm_apply]

end Ngon.Six.Many
