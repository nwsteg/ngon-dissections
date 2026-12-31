import StripeSelection
import StripeCuts

/-!
# Finite polygonal stripe sets

All bucket tests are restricted to a patch of the unit disk.
One full period of offsets sweeps across that patch.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory RegThree
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)

structure Patch (U : Set ℂ) : Prop where
  cut : Cut U
  norm : ∀ z ∈ U, ‖z‖ ≤ 1

variable {U : Set ℂ} {n r L q : ℕ}

theorem Patch.finite (h : Patch U) : volume U ≠ ⊤ :=
  ((measure_mono (show U ⊆ closedBall (0:ℂ) 1 from fun z hz => by
    rw [mem_closedBall,dist_zero_right]; exact h.norm _ hz)).trans_lt measure_closedBall_lt_top).ne

theorem Patch.sub {V : Set ℂ} (h : Patch U) (hv : Cut V) (hs : V ⊆ U) : Patch V :=
  ⟨hv,fun _ hz => h.norm _ (hs hz)⟩

theorem phase_form (x : ℂ) : Form (phase x) := by
  refine ⟨x.re,-x.im,0,fun z => ?_⟩
  rw [phase,mul_re]
  ring

theorem Patch.bucket (h : Patch U) (x : ℂ) (q : ℕ) (k : ℤ) :
    Patch (bucket x U q k) := by
  refine h.sub ?_ (fun _ hz => hz.1)
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  let S := fun (m : Seven.Indices N) (z : ℂ) =>
    ⌊phase x z⌋ = m.val ∧ k ≡ m.val [ZMOD (q:ℤ)]
  have hc (m : ℤ) : Rule fun z => ⌊phase x z⌋ = m :=
    ((Rule.le (Form.const (m:ℝ)) (phase_form x)).both
      ((Rule.lt ((Form.const ((m:ℝ)+1)).sub (phase_form x))).congr
        (q := fun z => phase x z < (m:ℝ)+1) (fun _ => sub_pos))).congr
        fun _ => Int.floor_eq_iff.symm
  have hd : Rule (fun z => ∃ m, S m z) :=
    Rule.some_index (p := S) (fun m => (hc m.val).both (Rule.const _))
  apply (h.cut.both hd).congr
  intro z
  constructor
  · rintro ⟨hz,m,he,hh⟩
    exact ⟨hz,he ▸ hh⟩
  · rintro ⟨hz,he⟩
    have hl : |phase x z| < N := by
      refine (abs_re_le_norm (z*x)).trans_lt ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg x) (h.norm _ hz)).trans_lt hN
    have hm : ⌊phase x z⌋ ∈ Finset.Ico (-(N:ℤ)) (N:ℤ) := by
      rw [Finset.mem_Ico,Int.le_floor,Int.floor_lt,Int.cast_neg,Int.cast_natCast]
      exact ⟨(abs_lt.mp hl).1.le,(abs_lt.mp hl).2⟩
    exact ⟨hz,⟨_,hm⟩,rfl,he⟩

theorem Patch.selected (h : Patch U) (x : ℂ) (r L : ℕ) (d : ℤ) (i : Fin n) :
    Patch (select x U r L d i) :=
  h.sub (cut_iUnion fun _ => (h.bucket x (r*L) _).cut) (selected_in ..)

theorem cover_one (x : ℂ) (U : Set ℂ) (hq : 0 < q) (k : ℤ) :
    (⋃ d : Fin q, bucket x U q (d.val + k)) = U := by
  refine Subset.antisymm (iUnion_subset fun i _ hz => hz.1) ?_
  intro z hz
  let a := ⌊phase x z⌋ - k
  have hp : (0:ℤ) < q := by exact_mod_cast hq
  have hl := Int.emod_nonneg a hp.ne'
  refine mem_iUnion.mpr ⟨⟨(a%q).toNat,(Int.toNat_lt hl).mpr (Int.emod_lt_of_pos a hp)⟩,hz,?_⟩
  simpa only [a,Int.toNat_of_nonneg hl,sub_add_cancel] using (Int.mod_modEq a q).add_right k

theorem sum_one (x : ℂ) (U : Set ℂ) (hq : 0 < q) (k : ℤ) :
    area U ≤ ∑ d : Fin q, area (bucket x U q (d.val + k)) := by
  conv_lhs => rw [← cover_one x U hq k]
  exact measureReal_iUnion_fintype_le _

theorem buckets_disjoint (x : ℂ) (U : Set ℂ) (hr : 0 < r) (L : ℕ) (k : ℤ) :
    Pairwise (fun u v : Fin (L-2) =>
      Disjoint (bucket x U (r*L) (k+u.val)) (bucket x U (r*L) (k+v.val))) := by
  intro u v hne
  apply disjoint_left.mpr
  rintro z ⟨_,hu⟩ ⟨_,hv⟩
  have hh := (hu.trans hv.symm).sub_right k
  rw [add_sub_cancel_left,add_sub_cancel_left] at hh
  have hl := Nat.le_mul_of_pos_left L hr
  rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hh
  omega

end Ngon.Six.Many
