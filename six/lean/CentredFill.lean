import Descent

/-!
# A confinement theorem at the natural rotation order

In the translated coordinates all intermediate sets lie in the
translated polygon. Postcompose all six placements by the same
translation to recover the required target centred at the origin.
-/
noncomputable section
namespace Ngon.Six.Transport.Tight
open Set Complex Metric
open OddFour (body alpha root)
open scoped ComplexConjugate
open RegThree Filter
open OddFour (Flat)
open Views (Slots motions SignedCount Common ExactPeriod)

def offset (L : Axes) : Axes where
  r z := L.r (z-O)
  s z := L.s (z-O)
  hr := L.hr.comp (Flat.id.sub (.const O))
  hs := L.hs.comp (Flat.id.sub (.const O))

theorem offset_step {L : Axes} {v : ℂ} {r s : ℝ} (h : L.acts v r s) :
    (offset L).acts v r s := by
  intro z
  simp only [offset,add_sub_right_comm z v O]
  exact h _

variable {N n : ℕ} {b θ : ℝ}

theorem Data.exchange (h : Data N n b) : Exchange (shape N) b n where
  slide ht hc hx hy := h.transport (generated_shift ht) hc hx hy
  copy hc hx := h.copies hc hx

theorem Data.sector [NeZero N] (h : Data N n b) (hs : Supports N n)
    (ht : Shift b (angle n) (1/6)) (i : Fin N) :
    Legal (shape N) b (angle n) (ink (Tight.offset (Transport.sector i)).tri) := by
  have hn : 7 ≤ N := h.sides.trans h.size
  have hz := (primitive (show 0 < N by omega)).pow_eq_one
  have he : ray i ^ N = 1 := by rw [ray,← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  have ha := ht.support h.order hs he
  have hc := ha.support h.order hs hz
  have hn' : 3 ≤ N := by omega
  refine h.exchange.triangle ?_ ?_ (offset_step (radial_step hn' i))
    (offset_step (median_step hn' i)) ?_
  · convert ha.add ha using 1
    ring
  · convert ha.add hc using 1
    ring
  · exact fun _ hz => sector_subset hn' i hz

theorem Data.half (h : Data N n b) (hs : Supports N n) (ht : Shift b (angle n) (1/6)) :
    Legal (shape N) b (angle n) (fun z => half_sum N (z-O)) := by
  have hn : 7 ≤ N := h.sides.trans h.size
  let : NeZero N := ⟨by omega⟩
  have he : (fun z => half_sum N (z-O)) = ∑ i : Fin N, ink (Tight.offset (Transport.sector i)).tri := by
    funext z
    simp only [half_sum,Finset.sum_apply,ink,Axes.tri,Tight.offset,mem_ofPred_eq]
  rw [he]
  exact Legal.sum _ fun i _ => h.sector hs ht i

def place (b θ : ℝ) (i : Slots) : Iso :=
  (motions b θ i).trans (IsometryEquiv.addRight (-O))

theorem place_apply (b θ : ℝ) (i : Slots) (z : ℂ) :
    place b θ i z = motions b θ i z - O := by
  simp only [place,IsometryEquiv.trans_apply,IsometryEquiv.addRight_apply,sub_eq_add_neg]

theorem count (b θ : ℝ) (z : ℂ) (f : ℂ → ℤ) :
    ∑ i, f ((place b θ i).symm z) = six b θ f (z+O) := by
  rw [← Views.motion_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  congr 1
  apply (place b θ i).injective
  rw [IsometryEquiv.apply_symm_apply,place_apply,IsometryEquiv.apply_symm_apply,add_sub_cancel_right]

theorem period {k : ℕ} : Common (place b θ) k ↔ Common (motions b θ) k := by
  constructor
  · intro h i j t a he
    apply h i j (t-O+a*O)
    intro z
    rw [place_apply,place_apply,he]
    ring
  · intro h i j t a he
    apply h i j (t+O-a*O)
    intro z
    have h' := he z
    rw [place_apply,place_apply] at h'
    linear_combination h'

theorem exact (b : ℝ) (hn : 0 < n) : ExactPeriod (place b (angle n)) n :=
  ⟨period.mpr (Views.period_of_motions b hn),fun _ hk =>
    Views.least_period b hn (period.mp hk)⟩

theorem Data.six (h : Data N n b) (hs : Supports N n) (ht : Shift b (angle n) (1/6)) :
    ∃ f, SignedCount N (place b (angle n)) f := by
  have hn : 7 ≤ N := h.sides.trans h.size
  have hn' : 3 ≤ N := by omega
  obtain ⟨f,hf,hi,he⟩ := (h.half hs ht).prototype (symm_shape N)
  refine ⟨f,hf,?_,?_⟩
  · rintro z hz ⟨s,i⟩
    rw [place_apply]
    change motions b (angle n) (s,i) z ∈ shape N
    obtain ⟨h₀,h₁,h₂⟩ := hi z hz
    have h₃ := (symm_shape N _).mpr h₀
    have h₄ := (symm_shape N _).mpr h₁
    have h₅ := (symm_shape N _).mpr h₂
    rw [Views.motion_at]
    have hj : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hj with rfl|rfl|rfl <;> cases s <;>
      simp [arc_zero,h₀,h₁,h₂,h₃,h₄,h₅]
  · have hc : Cut (body N) := RegularDissection.polygon_rule hn'
    have hh := (hf.six b (angle n)).pre (Flat.id.add (.const O))
    simp only [count]
    apply off_lines_of_residual hh (.cut hc)
    filter_upwards [half_cover hn'] with z hz
    rw [he,add_sub_cancel_right,map_add,conj_O,add_sub_cancel_right,hz]

end Ngon.Six.Transport.Tight
