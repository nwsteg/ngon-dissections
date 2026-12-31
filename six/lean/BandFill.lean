import GridSector
import BandPrototype
import ManyPeriod

/-!
# The same 2r placements as in the ordinary packing theorem

The construction of rows used a real translate of the target.
Move it and the prototype back by that common amount. This keeps
the step-function and confinement assertions unchanged.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)

open Filter
open Views (SignedCount)
open Many (Index)
variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ} {m : Iso}
variable {f g : ℂ → ℤ}

theorem translate_arc (b θ : ℝ) (z : ℂ) :
    arc ((b:ℂ)*I) θ z + O = arc (centre b) θ (z+O) := by
  rw [← centre_eq,arc,arc]
  ring

theorem sum_step (hf : Step f) (b θ : ℝ) (r : ℕ) : Step (read b θ r f) := by
  induction r with
  | zero =>
    rw [show read b θ 0 f = 0 by funext z; simp [read]]
    exact .zero
  | succ r ih =>
    rw [show read b θ (r+1) f = read b θ r f +
      (fun z => f (arc (centre b) (-(r*θ)) z)) by
        funext z
        rw [read,Finset.sum_range_succ,Pi.add_apply,read]]
    exact ih.add (hf.pre (arc_flat ..))

theorem both_step (hf : Step f) (b θ : ℝ) (r : ℕ) : Step (both b θ r f) :=
  (sum_step hf b θ r).add ((sum_step hf b θ r).pre Flat.star)

theorem inverse (n r : ℕ) (b : ℝ) (s : Bool) (j : Fin r) (z : ℂ) :
    (Many.place n r ((b:ℂ)*I) (s,j)).symm z + O =
      arc (centre b) (-(j.val * angle n)) ((if s then conj z else z)+O) := by
  rw [← translate_arc]
  cases s <;> rfl

theorem placement_sum (n r : ℕ) (b : ℝ) (z : ℂ) (f : ℂ → ℤ) :
    ∑ i, f ((Many.place n r ((b:ℂ)*I) i).symm z + O) = both b (angle n) r f (z+O) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm,both,map_add,conj_O]
  simp only [inverse,ite_true,Bool.false_eq_true,ite_false]
  exact congrArg₂ (· + ·)
    (Fin.sum_univ_eq_sum_range (fun j => f (arc (centre b) (-(j * angle n)) (z+O))) r)
    (Fin.sum_univ_eq_sum_range (fun j => f (arc (centre b) (-(j * angle n)) (conj z+O))) r)

theorem Setup.signed (h : Setup N n r b) (hs : Supports N n)
    (ht : Shift b (angle n) (1/(4*r))) :
    ∃ f, SignedCount N (Many.place n r ((b:ℂ)*I)) f := by
  have hn : 5 ≤ N := h.five.trans h.size
  have hn' : 3 ≤ N := by omega
  obtain ⟨f,hf,hi,he⟩ := (h.half hs ht).prototype (symm_shape N)
  refine ⟨fun z => f (z+O),hf.pre (Flat.id.add (.const O)),?_,?_⟩
  · rintro z hz ⟨s,j⟩
    have hm := hi (z+O) hz j.val j.isLt
    change arc (centre b) (j.val*angle n) (z+O) - O ∈ body N at hm
    rw [← translate_arc,add_sub_cancel_right] at hm
    cases s
    · exact hm
    exact OddFour.conj_mem_body.mpr hm
  · have hc : Cut (body N) := RegularDissection.polygon_rule hn'
    have hh := (both_step hf b (angle n) r).pre (Flat.id.add (.const O))
    simp only [placement_sum]
    apply off_lines_of_residual hh (.cut hc)
    filter_upwards [half_cover hn'] with z hz
    rw [he,add_sub_cancel_right,map_add,conj_O,add_sub_cancel_right,hz]

end Ngon.Six.Bands
