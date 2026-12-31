import Patch
import TurnOrder
import WaveSum

/-!
# Signed sums of consecutive copies

The length is arbitrary. Two consecutive legal rows differ by just
their endpoints. In a region where all powers of a rotation fit,
this allows any comparison along its orbit if the row length is
coprime to the rotation period.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open OddFour (body alpha root Flat Form)
open Transport


def row (u θ : ℝ) (U : Set ℂ) (r : ℕ) :=
  ∑ j ∈ Finset.range r, ink (arc (centre u) (j*θ) '' U)

inductive Built (P : Set ℂ) (b θ : ℝ) (r : ℕ) : (ℂ → ℤ) → Prop
  | zero : Built P b θ r 0
  | block {u : ℝ} {U : Set ℂ} (ha : axis b u) (hc : Cut U)
      (h : ∀ j : ℕ, j < r → arc (centre u) (j*θ) '' U ⊆ P) :
      Built P b θ r (row u θ U r)
  | add {f g} (hf : Built P b θ r f) (hg : Built P b θ r g) : Built P b θ r (f+g)
  | sub {f g} (hf : Built P b θ r f) (hg : Built P b θ r g) : Built P b θ r (f-g)

variable {b u θ : ℝ} {n N r k : ℕ} {P U V : Set ℂ}
variable {f g : ℂ → ℤ}

theorem Built.sum {ι : Type*} (s : Finset ι) {a : ι → ℂ → ℤ}
    (h : ∀ i ∈ s, Built P b θ r (a i)) : Built P b θ r (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Built.nat (h : Built P b θ r f) (k : ℕ) : Built P b θ r (k • f) := by
  induction k with
  | zero => rw [zero_smul]; exact .zero
  | succ k ih => rw [succ_nsmul]; exact ih.add h

theorem pivot (hu : axis b u) (hc : Cut U)
    (h : ∀ t : ℝ, arc (centre u) t '' U ⊆ P) (r : ℕ) :
    Built P b θ r (ink U - ink (arc (centre u) (r*θ) '' U)) := by
  let a := centre u
  let A (j : ℕ) := ink (arc a (j*θ) '' U)
  have h₁ : Built P b θ r (∑ j ∈ Finset.range r, A j) :=
    .block hu hc (fun j _ => h _)
  have h₂ : Built P b θ r (∑ j ∈ Finset.range r, A (j+1)) := by
    have he : ∀ j : ℕ, arc a (j*θ) '' (arc a θ '' U) = arc a ((↑(j+1:ℕ))*θ) '' U := by
      intro j
      simp only [image_image,← arc_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hw := Built.block (r := r) (θ := θ) hu (hc.turned a θ)
      (fun j _ => (he j).subset.trans (h _))
    change Built P b θ r (∑ j ∈ Finset.range r, ink (arc a (j*θ) '' (arc a θ '' U))) at hw
    simp only [he] at hw
    exact hw
  have hz : A 0 = ink U := by simp [A,arc_zero]
  have hw := h₁.sub h₂
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' A r, hz] at hw
  exact hw

theorem run (hu : axis b u) (hc : Cut U) (h : ∀ t : ℝ, arc (centre u) t '' U ⊆ P)
    (r j : ℕ) :
    Built P b θ r (ink U - ink (arc (centre u) (j*(r*θ)) '' U)) := by
  induction j with
  | zero => simp [arc_zero]; exact .zero
  | succ j ih =>
    let x := (j:ℝ)*(r*θ)
    have hw := pivot (θ := θ) hu (hc.turned (centre u) x)
      (fun t => by rw [image_image]; simpa only [← arc_add] using h (t+x)) r
    have he := ih.add hw
    rw [sub_add_sub_cancel,image_image] at he
    simp only [Nat.cast_succ,add_mul,one_mul,add_comm ((j:ℝ)*_),← arc_add,x] at he ⊢
    exact he

theorem jump (hu : axis b u) (hc : Cut U) (h : ∀ t : ℝ, arc (centre u) t '' U ⊆ P)
    (hn : 0 < n) (hr : r.Coprime n) :
    Built P b (angle n) r (ink U - ink (arc (centre u) (3*angle n) '' U)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp := (primitive hn).pow_of_coprime r hr
  have hz : (root n ^ 3)^n = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,(primitive hn).pow_eq_one,one_pow]
  obtain ⟨j,_,hj⟩ := hp.eq_pow_of_pow_eq_one hz
  have he : arc (centre u) ((j:ℝ)*(r*angle n)) = arc (centre u) (3*angle n) := by
    funext z
    rw [arc,arc,Frequencies.wave_pow,Frequencies.wave_pow,← root_circle,hj]
    have hw := Frequencies.wave_pow 3 (angle n)
    rw [← root_circle] at hw
    norm_num at hw
    rw [hw]
  rw [← he]
  exact run hu hc h r j

end Ngon.Six.Bands
