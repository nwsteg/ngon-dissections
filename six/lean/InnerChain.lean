import OutsideChain

/-!
# A whole strip of the three-point conflicts

The test survives a perturbation of norm d/20 at every point
of a segment parallel to the side. This is useful for both the
area bound and the generic-point argument.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate

def Band (d : ℝ) (x : ℂ) :=
  ∃ u v : ℝ, 0 ≤ u ∧ d ≤ v ∧ u + v = 1-d/10 ∧
    ‖x - (u*D^2 + v*D^3)‖ < d/20

variable {d u v : ℝ} {x y z : ℂ}

theorem padded (i j : ℕ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v < 1)
    (hz : ‖z‖ < (1-u-v)/2) : (u:ℂ)*D^i + (v:ℂ)*D^j + z ∈ P := by
  let c := 1-u-v
  have hc : 0 < c := by unfold c; linarith
  let a := c⁻¹ • z
  have ha : a ∈ P := by
    apply Transport.disk_in_body (by decide : 7 ≤ 7)
    rw [show a = c⁻¹ • z from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,
      inv_mul_le_iff₀ hc]
    unfold c
    linarith [show 0 < 1-u-v from hc]
  let w : Fin 3 → ℝ := ![u,v,c]
  let p : Fin 3 → ℂ := ![D^i,D^j,a]
  have hw (k : Fin 3) (_ : k ∈ Finset.univ) : 0 ≤ w k := by
    fin_cases k
    · exact hu
    · exact hv
    · exact hc.le
  have ht : ∑ k, w k = 1 := by simp [Fin.sum_univ_three,w,c]
  have hp (k : Fin 3) (_ : k ∈ Finset.univ) : p k ∈ body 7 := by
    fin_cases k
    · exact tip _
    · exact tip _
    · exact ha
  have hh := (OddFour.body_convex 7).sum_mem hw ht hp
  rw [Fin.sum_univ_three] at hh
  change u • D^i + v • D^j + c • (c⁻¹ • z) ∈ P at hh
  rwa [smul_inv_smul₀ hc.ne',real_smul,real_smul] at hh

theorem Band.inside (h : Band d x) (hd : 0 < d)
    (hy : y = turn d x) (hz : z = turn (-d) y) :
    x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ shallow d x := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := h
  let e : ℂ := x - (u*D^2 + v*D^3)
  have hw : x = u*D^2 + v*D^3 + e := by unfold e; ring
  have h₁ : y = u*D^3 + ((v-d:ℝ):ℂ)*D^4 + D*e := by
    rw [hy,turn_at,hw,ofReal_sub]
    ring
  have h₂ : z = ((u+d:ℝ):ℂ)*D^4 + ((v-d:ℝ):ℂ)*D^5 + D*(D*e) := by
    rw [hz,mate_at,h₁,ofReal_add]
    ring
  have he' : ‖e‖ < d/20 := he
  have hm : ‖D*e‖ < d/20 := by rwa [norm_mul,unit,one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hw]
    exact padded _ _ hu (by linarith) (by linarith) (by linarith)
  · rw [h₁]
    exact padded _ _ hu (by linarith) (by linarith) (by linarith)
  · rw [h₂]
    apply padded <;> try linarith
    rw [norm_mul,unit,one_mul]
    linarith
  · have hh : (D*x).re = (u+v)*G + (D*e).re := by
      rw [hw,show D*((u:ℂ)*D^2+v*D^3+e) = u*D^3 + v*D^4 + D*e by ring,
        add_re,add_re,mul_re,mul_re,ofReal_re,ofReal_im,ofReal_re,ofReal_im,fourth,← G]
      ring
    have hg : -1 ≤ G := by rw [third]; linarith [Real.cos_le_one (alpha 7)]
    have hk := (re_le_norm (D*e)).trans_lt hm
    rw [hs] at hh
    unfold shallow
    nlinarith

theorem Band.open (d : ℝ) : IsOpen {x | Band d x} := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨u,v,hu,hv,hs,he⟩
  refine ⟨d/20 - ‖x - (u*D^2 + v*D^3)‖,by linarith,?_⟩
  intro y hy
  rw [mem_ball,dist_eq_norm] at hy
  exact ⟨u,v,hu,hv,hs,(Transport.Tight.norm_delta _ x _).trans_lt (by linarith)⟩

theorem Band.some (hd : 0 < d) (hi : d ≤ 10/11) : {x | Band d x}.Nonempty := by
  exact ⟨_,0,1-d/10,le_rfl,by linarith,by ring,by rw [sub_self,norm_zero]; linarith⟩

end Ngon.Six.Seven
