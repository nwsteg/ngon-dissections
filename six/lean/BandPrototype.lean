import BandRows
import Prototype

/-!
# Reading both orientations from a single pattern

Conjugation reverses the order of a row. For the lower centre change
the starting point to the other end, then conjugate. Each operation
respects the requirement on the full support, including boundaries.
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
def Safe (P : Set ℂ) (b θ : ℝ) (r : ℕ) (f : ℂ → ℤ) :=
  ∀ z, f z ≠ 0 → ∀ j : ℕ, j < r → arc (centre b) (j*θ) z ∈ P

def read (b θ : ℝ) (r : ℕ) (f : ℂ → ℤ) (z : ℂ) :=
  ∑ j ∈ Finset.range r, f (arc (centre b) (-(j*θ)) z)

def turnBack (b θ : ℝ) (r : ℕ) (f : ℂ → ℤ) (z : ℂ) :=
  f (conj (arc (centre b) (↑(r-1:ℕ)*θ) z))

def both (b θ : ℝ) (r : ℕ) (f : ℂ → ℤ) (z : ℂ) :=
  read b θ r f z + read b θ r f (conj z)

theorem Safe.add (hf : Safe P b θ r f) (hg : Safe P b θ r g) : Safe P b θ r (f+g) := by
  intro z h
  by_cases hz : f z = 0
  · apply hg z
    simpa [hz] using h
  exact hf z hz

theorem Safe.sub (hf : Safe P b θ r f) (hg : Safe P b θ r g) : Safe P b θ r (f-g) := by
  intro z h
  by_cases hz : f z = 0
  · apply hg z
    simpa [hz] using h
  exact hf z hz

theorem Safe.cut (h : ∀ j : ℕ, j < r → arc (centre b) (j*θ) '' U ⊆ P) :
    Safe P b θ r (ink U) := by
  intro z hz j hj
  exact h j hj (mem_image_of_mem _ (by simpa [ink] using hz))

theorem Safe.reverse (hp : Symmetric P) (hf : Safe P (-b) θ r f) :
    Safe P b θ r (turnBack b θ r f) := by
  intro z hz j hj
  have ht := hf _ hz (r-1-j) (by omega)
  apply (hp _).mp
  have he : (↑(r-1-j:ℕ))*θ + -(↑(r-1:ℕ)*θ) = -(j*θ) := by
    rw [Nat.cast_sub (show j ≤ r-1 by omega)]
    ring
  rw [arc_mirror,← arc_add,he] at ht
  rwa [arc_mirror]

theorem evaluate (b θ : ℝ) (r : ℕ) (U : Set ℂ) (z : ℂ) :
    row b θ U r z = read b θ r (ink U) z := by
  have he (t : ℝ) := ink_image (arc_back (centre b) t)
    (show Function.RightInverse (arc (centre b) (-t)) (arc (centre b) t)
      from fun z => arc_cancel ..) U z
  simp only [row,Finset.sum_apply,read,he]

theorem reverse_sum (b θ : ℝ) (r : ℕ) (f : ℂ → ℤ) (z : ℂ) :
    read b θ r (turnBack b θ r f) z = read (-b) θ r f (conj z) := by
  unfold read
  rw [← Finset.sum_range_reflect (fun j : ℕ => f (arc (centre (-b)) (-(j*θ)) (conj z)))]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have he := Finset.mem_range.mp hj
  have ht : -(↑(r-1:ℕ)*θ + -(j*θ)) = -(↑(r-1-j:ℕ)*θ) := by
    rw [Nat.cast_sub (show j ≤ r-1 by omega)]
    ring
  rw [turnBack,← arc_add,arc_mirror,ht]

theorem Built.prototype (hp : Symmetric P) (hw : Built P b θ r f) :
    ∃ g, Step g ∧ Safe P b θ r g ∧ ∀ z, both b θ r g z = f z + f (conj z) := by
  induction hw with
  | zero => exact ⟨0,.zero,by simp [Safe],by simp [both,read]⟩
  | @block u U ha hc hw =>
    have hs := Safe.cut hw
    rcases ha with rfl|rfl
    · exact ⟨ink U,.cut hc,hs,fun z => by rw [both,evaluate,evaluate]⟩
    refine ⟨turnBack b θ r (ink U),(Step.cut hc).pre
      (Flat.star.comp (arc_flat _ _)),hs.reverse hp,?_⟩
    intro z
    rw [both,reverse_sum,reverse_sum,starRingEnd_self_apply,evaluate,evaluate,add_comm]
  | add _ _ ih ig =>
    obtain ⟨f,hf,hf',p⟩ := ih
    obtain ⟨g,hg,hg',q⟩ := ig
    refine ⟨_,hf.add hg,hf'.add hg',fun z => ?_⟩
    have he : both b θ r (f+g) z = both b θ r f z + both b θ r g z := by
      simp only [both,read,Pi.add_apply,Finset.sum_add_distrib]
      abel
    rw [he,p,q,Pi.add_apply,Pi.add_apply]
    abel
  | sub _ _ ih ig =>
    obtain ⟨f,hf,hf',p⟩ := ih
    obtain ⟨g,hg,hg',q⟩ := ig
    refine ⟨_,hf.sub hg,hf'.sub hg',fun z => ?_⟩
    have he : both b θ r (f-g) z = both b θ r f z - both b θ r g z := by
      simp only [both,read,Pi.sub_apply,Finset.sum_sub_distrib]
      abel
    rw [he,p,q,Pi.sub_apply,Pi.sub_apply]
    abel

end Ngon.Six.Bands
