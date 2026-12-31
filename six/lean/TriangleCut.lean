import ThreeCopies

/-!
# Two triples in a triangular grid

In coordinates r,s the three inner cells are unit squares. The other
three are unit triangles. The half-open convention makes the partition
pointwise disjoint, with only the outer sloping edge omitted.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set
open OddFour (Rule Form)
open scoped Classical

structure Axes where
  r : ℂ → ℝ
  s : ℂ → ℝ
  hr : Form r
  hs : Form s

namespace Axes

variable (L : Axes)

def tri := {z | 0 ≤ L.r z ∧ 0 ≤ L.s z ∧ L.r z + L.s z < 3}

def box (a b : ℝ) := {z | a ≤ L.r z ∧ L.r z < a+1 ∧ b ≤ L.s z ∧ L.s z < b+1}

def cap (a b : ℝ) := {z | a ≤ L.r z ∧ b ≤ L.s z ∧ L.r z + L.s z < a+b+1}

def acts (v : ℂ) (a b : ℝ) :=
  ∀ z, L.r (z+v) = L.r z + a ∧ L.s (z+v) = L.s z + b

variable {L} {v w : ℂ} {a b d e : ℝ}

theorem acts.sub (hv : L.acts v a b) (hw : L.acts w d e) :
    L.acts (v-w) (a-d) (b-e) := by
  intro z
  have h₁ := hv z
  have h₂ := hw (z+(v-w))
  rw [show z+(v-w)+w = z+v by abel] at h₂
  constructor <;> linarith

theorem box_image (hv : L.acts v a b) (p t : ℝ) :
    (fun z => z+v) '' L.box p t = L.box (p+a) (t+b) := by
  ext z
  have he (x : ℂ) : x ∈ L.box p t ↔ x+v ∈ L.box (p+a) (t+b) := by
    simp only [box,mem_ofPred_eq,(hv x).1,(hv x).2]
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).mp hx
  · exact fun h => ⟨z-v,(he _).mpr (by simpa using h),sub_add_cancel ..⟩

theorem cap_image (hv : L.acts v a b) (p t : ℝ) :
    (fun z => z+v) '' L.cap p t = L.cap (p+a) (t+b) := by
  ext z
  have he (x : ℂ) : x ∈ L.cap p t ↔ x+v ∈ L.cap (p+a) (t+b) := by
    simp only [cap,mem_ofPred_eq,(hv x).1,(hv x).2]
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).mp hx
  · exact fun h => ⟨z-v,(he _).mpr (by simpa using h),sub_add_cancel ..⟩

private theorem test {f : ℂ → ℝ} (hf : Form f) (c : ℝ) : Rule (fun z => f z < c) :=
  (Rule.lt ((Form.const c).sub hf)).congr (fun _ => sub_pos)

theorem box_cut (L : Axes) (p t : ℝ) : Cut (L.box p t) :=
  (Rule.le (.const _) L.hr).both ((test L.hr _).both
    ((Rule.le (.const _) L.hs).both (test L.hs _)))

theorem cap_cut (L : Axes) (p t : ℝ) : Cut (L.cap p t) :=
  (Rule.le (.const _) L.hr).both ((Rule.le (.const _) L.hs).both (test (L.hr.add L.hs) _))

theorem box_subset (L : Axes) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    L.box a b ⊆ L.tri := by
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨ha.trans h₁,hb.trans h₃,by linarith⟩

theorem cap_subset (L : Axes) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 2) :
    L.cap a b ⊆ L.tri := by
  rintro z ⟨h₁,h₂,h₃⟩
  exact ⟨ha.trans h₁,hb.trans h₂,by linarith⟩

set_option maxHeartbeats 800000 in
theorem partition (L : Axes) : ink L.tri =
    (ink (L.box 0 0) + ink (L.box 1 0) + ink (L.box 0 1)) +
    (ink (L.cap 2 0) + ink (L.cap 1 1) + ink (L.cap 0 2)) := by
  funext z
  simp only [ink,tri,box,cap,Pi.add_apply,mem_ofPred_eq]
  grind

end Axes

end Ngon.Six.Transport
