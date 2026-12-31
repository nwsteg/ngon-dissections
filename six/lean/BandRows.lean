import BandDrop

/-!
# Reading a negative row backwards

Choose a row of r positions on a quadrant. Split off the first term.
The r-1 remaining terms are all in the next smaller layer.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)


variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ} {m : Iso}
variable {f g : ℂ → ℤ}
variable {x y : ℝ}

theorem reverse_parameter (θ : ℝ) {j r : ℕ} (hj : j < r) :
    (j:ℝ)*θ + -(↑(r-1:ℕ)*θ) = (↑(r-1-j:ℕ))*(-θ) := by
  rw [Nat.cast_sub (show j ≤ r-1 by omega)]
  ring

theorem backward (hu : axis b u) (hc : Cut U)
    (hw : ∀ j : ℕ, j < r → arc (centre u) (j*(-θ)) '' U ⊆ P) :
    Built P b θ r (row u (-θ) U r) := by
  let W := arc (centre u) (-(↑(r-1:ℕ)*θ)) '' U
  have he (j : ℕ) (hj : j < r) : arc (centre u) (j*θ) '' W =
      arc (centre u) (↑(r-1-j:ℕ)*(-θ)) '' U := by
    simp only [W,image_image,← arc_add,reverse_parameter θ hj]
  have hb : Built P b θ r (row u θ W r) :=
    .block hu (hc.turned ..) (fun j hj => (he j hj).subset.trans (hw _ (by omega)))
  suffices row u θ W r = row u (-θ) U r by rwa [← this]
  rw [row,row,← Finset.sum_range_reflect (fun j : ℕ => ink (arc (centre u) (j*(-θ)) '' U))]
  exact Finset.sum_congr rfl fun j hj => congrArg ink (he j (Finset.mem_range.mp hj))

theorem generated_run (ho : Order n) (hu : axis b u) (hs : Sign x) (j : ℕ) :
    Generated b (angle n) (revolve (centre u) (j * (x*angle n))) := by
  have ht : Generated b (angle n) (revolve (centre u) (x*angle n)) := by
    rcases hs with rfl|rfl
    · rw [one_mul]
      exact generated_turn ho hu
    · rw [neg_one_mul]
      have he : revolve (centre u) (-angle n) = (revolve (centre u) (angle n)).symm := by
        ext z : 1
        rfl
      rw [he]
      exact (generated_turn ho hu).symm
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    have he : revolve (centre u) 0 = IsometryEquiv.addRight (0:ℂ) := by
      ext z : 1
      change arc _ _ z = z + 0
      rw [arc_zero,add_zero]
    rw [he]
    exact generated_shift .zero
  | succ j ih =>
    convert ih.trans ht using 1
    ext z : 1
    change arc _ _ _ = arc _ _ (arc _ _ _)
    rw [← arc_add,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem Setup.row (h : Setup N n r b) (hx : Sign x) (hy : Sign y)
    (hc : Cut U) (hu : U ⊆ layer N n b (k+1)) (hq : ∀ z ∈ U, quadrant x y z) :
    ∃ g : ℕ → Iso, (∀ j, Generated b (angle n) (g j)) ∧
      (∀ j, j < r-1 → g j '' U ⊆ layer N n b k) ∧
      Built (shape N) b (angle n) r
        (ink U + ∑ j ∈ Finset.range (r-1), ink (g j '' U)) := by
  let t := face x y * angle n
  let u := y*b
  have hh (j : ℕ) (hj : j < r) : arc (centre u) (j*t) '' U ⊆ shape N := by
    by_cases hz : j = 0
    · subst j
      simpa [arc_zero] using hu.trans (layer_space ..)
    exact (h.lower hx hy (by omega) hj hu hq).trans (layer_space ..)
  refine ⟨fun j => revolve (centre u) (((j+1:ℕ):ℝ)*t),
    fun j => generated_run h.order (hy.axis b) (hx.face hy) _,
    fun j hj => h.lower hx hy (by omega) (by omega) hu hq,?_⟩
  have hw : Built (shape N) b (angle n) r (Bands.row u t U r) := by
    rcases hx.face hy with ht|ht
    · rw [show t = angle n by unfold t; rw [ht,one_mul]] at hh ⊢
      exact .block (hy.axis b) hc hh
    · rw [show t = -angle n by unfold t; rw [ht,neg_one_mul]] at hh ⊢
      exact backward (hy.axis b) hc hh
  have he : Bands.row u t U r = ink U +
      ∑ j ∈ Finset.range (r-1), ink (arc (centre u) (((j+1:ℕ):ℝ)*t) '' U) := by
    have hr := h.count
    unfold Bands.row
    conv => lhs; arg 1; rw [show r = (r-1)+1 by omega]
    rw [Finset.sum_range_succ',Nat.cast_zero,zero_mul,show arc (centre u) 0 = id by funext z; exact arc_zero .., image_id,add_comm]
  rw [he] at hw
  exact hw

end Ngon.Six.Bands
