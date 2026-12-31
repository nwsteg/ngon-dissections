import Tiling
import Patch

/-!
# Endpoint counts for arbitrary integer weights

Look on the two sides of each ray. We ask for a constant value on a
neighbourhood of each point seen by the probe. A dense set of tests
then determines the recorded integer, even if boundaries have been
assigned arbitrary values.
-/
noncomputable section
namespace Ngon.Six.Views
open Set Filter Topology Complex RegThree AddMonoidAlgebra
open Transport (ink)

variable {z d e : ℂ} {f g : ℂ → ℤ} {a b : ℤ} {U : Set ℂ}

def Reading (f : ℂ → ℤ) (z d e : ℂ) (a : ℤ) :=
  ∀ᶠ x in probe z d e, ∀ᶠ w in 𝓝 x, f w = a

theorem Reading.equal (hf : Reading f z d e a) (hg : Reading g z d e b)
    (h : Dense {x | f x = g x}) : a = b := by
  obtain ⟨x,hx,hx'⟩ := (Eventually.and hf hg).exists
  obtain ⟨w,hw,hw₁,hw₂⟩ := h.inter_nhds_nonempty
    (t := {w | f w = a ∧ g w = b}) (hx.and hx')
  exact hw₁.symm.trans (hw.trans hw₂)

theorem Reading.binary (hf : Reading f z d e a) (hg : Reading g z d e b) (p : ℤ → ℤ → ℤ) :
    Reading (fun z => p (f z) (g z)) z d e (p a b) := by
  filter_upwards [hf,hg] with x hx hx'
  filter_upwards [hx,hx'] with w hw hw'
  rw [hw,hw']

theorem Reading.region (h : Region U) (hne : (e/d).im ≠ 0) :
    Reading (ink U) z d e (bit (Touch U z d e)) := by
  by_cases ht : Touch U z d e
  · rw [bit_true ht]
    filter_upwards [h.inside hne ht] with x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with w hw
    exact ite_eq_left hw
  rw [bit_false ht]
  filter_upwards [not_frequently.mp ht] with x hx
  filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with w hw
  exact ite_eq_right hw

def Endpoint (f : ℂ → ℤ) (z d : ℂ) (a : ℤ) :=
  ∃ p q r s, Reading f z d (d*I) p ∧ Reading f z d (-(d*I)) q ∧
    Reading f z (-d) ((-d)*I) r ∧ Reading f z (-d) (-((-d)*I)) s ∧
    a = -((p-q)+(r-s))

theorem Endpoint.equal (hf : Endpoint f z d a) (hg : Endpoint g z d b)
    (h : Dense {x | f x = g x}) : a = b := by
  obtain ⟨p,q,r,s,h₁,h₂,h₃,h₄,rfl⟩ := hf
  obtain ⟨p',q',r',s',g₁,g₂,g₃,g₄,rfl⟩ := hg
  rw [h₁.equal g₁ h,h₂.equal g₂ h,h₃.equal g₃ h,h₄.equal g₄ h]

theorem Endpoint.zero (z d : ℂ) : Endpoint 0 z d 0 := by
  have h (d e : ℂ) : Reading 0 z d e 0 := by simp [Reading]
  exact ⟨0,0,0,0,h _ _,h _ _,h _ _,h _ _,by simp⟩

theorem Endpoint.add (hf : Endpoint f z d a) (hg : Endpoint g z d b) :
    Endpoint (f+g) z d (a+b) := by
  obtain ⟨p,q,r,s,h₁,h₂,h₃,h₄,rfl⟩ := hf
  obtain ⟨p',q',r',s',g₁,g₂,g₃,g₄,rfl⟩ := hg
  exact ⟨_,_,_,_,h₁.binary g₁ (·+·),h₂.binary g₂ (·+·),h₃.binary g₃ (·+·),
    h₄.binary g₄ (·+·),by abel⟩

theorem Endpoint.sub (hf : Endpoint f z d a) (hg : Endpoint g z d b) :
    Endpoint (f-g) z d (a-b) := by
  obtain ⟨p,q,r,s,h₁,h₂,h₃,h₄,rfl⟩ := hf
  obtain ⟨p',q',r',s',g₁,g₂,g₃,g₄,rfl⟩ := hg
  exact ⟨_,_,_,_,h₁.binary g₁ (·-·),h₂.binary g₂ (·-·),h₃.binary g₃ (·-·),
    h₄.binary g₄ (·-·),by abel⟩

theorem Endpoint.region (h : Region U) (z : ℂ) (hd : d ≠ 0) :
    Endpoint (ink U) z d (tip U z d) :=
  ⟨_,_,_,_,Reading.region h (left_ne hd),Reading.region h (right_ne hd),
    Reading.region h (left_ne (neg_ne_zero.mpr hd)),
    Reading.region h (right_ne (neg_ne_zero.mpr hd)),rfl⟩

def Edges (f : ℂ → ℤ) (d : ℂ) (u : Mass) := ∀ z, Endpoint f z d (u.coeff z)

variable {u v : Mass}

theorem Edges.equal (hf : Edges f d u) (hg : Edges g d v)
    (h : Dense {x | f x = g x}) : u = v := by
  apply AddMonoidAlgebra.ext
  ext z
  exact (hf z).equal (hg z) h

theorem Edges.zero (d : ℂ) : Edges 0 d 0 := by
  intro z
  simpa using Endpoint.zero z d

theorem Edges.add (hf : Edges f d u) (hg : Edges g d v) : Edges (f+g) d (u+v) := by
  intro z
  rw [coeff_add,add_apply]
  exact (hf z).add (hg z)

theorem Edges.sub (hf : Edges f d u) (hg : Edges g d v) : Edges (f-g) d (u-v) := by
  intro z
  rw [coeff_sub,sub_apply]
  exact (hf z).sub (hg z)

theorem Edges.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℤ) (u : ι → Mass)
    (h : ∀ i, Edges (f i) d (u i)) : Edges (∑ i ∈ s, f i) d (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

end Ngon.Six.Views
