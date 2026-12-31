import Explicit
import LinearRegions

/-!
# Replacing a bounded step function by polygonal regions

The values on the boundary lines play no role. The closed regions
supplied by OddFour.polygonize have the same generic counts.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Set Filter
open scoped Classical
open Pentagon (complexToPlane)
open Transport (ink Step Cut OffLines)

theorem apply_coords (z : ℂ) : coords (complexToPlane z) = z := by
  change Complex.orthonormalBasisOneI.repr.symm (complexToPlane z) = z
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

theorem coord_mem {U : Set Plane} {z : ℂ} : z ∈ coords '' U ↔ complexToPlane z ∈ U := by
  rw [← coords.injective.mem_set_image,apply_coords]

theorem body_frame {n : ℕ} (hn : 0 < n) : OddFour.body n = frame n 1 := by
  ext z
  rw [← coords_polygon hn,coord_mem]
  rfl

theorem generic_transform {p : ℂ → Prop} (g : Iso) (h : ∀ᶠ x in residual ℂ, p x) :
    ∀ᶠ x in residual ℂ, p (g x) := by
  obtain ⟨U,ho,hd,hU⟩ := eventually_residual.mp h
  exact eventually_residual.mpr ⟨g ⁻¹' U,ho.preimage g.continuous,
    hd.preimage g.toHomeomorph.isOpenMap,fun _ hx => hU _ hx⟩

theorem dense_tests : OddFour.DenseTests (residual ℂ) := by
  intro p h
  obtain ⟨U,ho,hd,hU⟩ := eventually_residual.mp h
  apply (hd.preimage complexToPlane.symm.toHomeomorph.isOpenMap).mono
  intro x hx
  change p x
  simpa using hU (complexToPlane.symm x) hx

theorem avoids : OddFour.AvoidsLines (residual ℂ) := by
  intro f hf hn
  by_cases he : ∃ z, f z = 0
  · obtain ⟨x,hx⟩ := he
    obtain ⟨y,hy⟩ := hn
    let p := fun z => f (complexToPlane.symm z)
    have hm (z : ℂ) : p (complexToPlane z) = f z := by simp [p]
    have hp : RegularDissection.Coordinate p := by
      unfold RegularDissection.Coordinate
      simp only [hm]
      exact hf
    have he' : p (complexToPlane x) ≠ p (complexToPlane y) := by
      rw [hm,hm,hx]
      exact Ne.symm hy
    simpa only [hm] using Transport.residual_plane (hp.avoid ⟨_,_,he'⟩ 0)
  exact Eventually.of_forall fun z => not_exists.mp he z

theorem generic_of_lines {p : ℂ → Prop} (h : OffLines p) :
    ∀ᶠ z in residual ℂ, p z := by
  obtain ⟨s,hs⟩ := h
  have hh : ∀ᶠ z in residual ℂ, ∀ l ∈ s, l.val z ≠ 0 := by
    apply (eventually_all_finset s).mpr
    intro l _
    refine avoids l.property.1 ?_
    obtain ⟨x,y,hxy⟩ := l.property.2
    by_contra! h
    exact hxy ((h x).trans (h y).symm)
  exact hh.mono hs

variable {n : ℕ} {f : ℂ → ℤ}

theorem finite_cells {U : Set ℂ} (hc : Cut U) (hu : U ⊆ OddFour.body n) :
    ∃ g, LinearRegions g ∧ g =ᶠ[residual ℂ] ink U := by
  by_cases he : ∀ᶠ z in residual ℂ, z ∉ U
  · refine ⟨0,.zero,?_⟩
    filter_upwards [he] with z hz
    simp [ink,hz]
  have hk : IsCompact (OddFour.polygon n) :=
    (finite_range (OddFour.vertex n)).isCompact_convexHull ℝ
  have hb : ∀ᶠ z in residual ℂ, z ∈ U → complexToPlane z ∈ OddFour.polygon n :=
    Eventually.of_forall (fun _ hz => hu hz)
  obtain ⟨P,hp,ha⟩ := OddFour.polygonize dense_tests avoids hk hc hb he
  have hr := (show RegThree.Polygonal P from hp).transfer.1
  refine ⟨_,LinearRegions.region hr,?_⟩
  filter_upwards [ha] with z hz
  unfold ink
  exact if_congr (coord_mem.trans hz) rfl rfl

theorem truncated (hn : 3 ≤ n) (hf : Step f) :
    ∃ g, LinearRegions g ∧ g =ᶠ[residual ℂ] fun z => f z * ink (OddFour.body n) z := by
  induction hf with
  | zero => exact ⟨_,.zero,Eventually.of_forall fun z => by simp⟩
  | @cut U hc =>
    have hp : Cut (OddFour.body n) := RegularDissection.polygon_rule hn
    obtain ⟨g,hg,he⟩ := finite_cells (hc.inter hp) inter_subset_right
    refine ⟨_,hg,?_⟩
    filter_upwards [he] with z hz
    rw [hz]
    by_cases h : z ∈ U <;> simp [ink,h]
  | add _ _ ih ig =>
    obtain ⟨f,hf,h₁⟩ := ih
    obtain ⟨g,hg,h₂⟩ := ig
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [h₁,h₂] with z hz hw
    exact (congrArg₂ (·+·) hz hw).trans (add_mul ..).symm
  | sub _ _ ih ig =>
    obtain ⟨f,hf,h₁⟩ := ih
    obtain ⟨g,hg,h₂⟩ := ig
    refine ⟨_,hf.sub hg,?_⟩
    filter_upwards [h₁,h₂] with z hz hw
    exact (congrArg₂ (·-·) hz hw).trans (sub_mul ..).symm

theorem closed_regions (hn : 3 ≤ n) (hf : Step f)
    (hc : ∀ z, f z ≠ 0 → z ∈ OddFour.body n) :
    ∃ g, LinearRegions g ∧ g =ᶠ[residual ℂ] f := by
  obtain ⟨g,hg,he⟩ := truncated hn hf
  refine ⟨_,hg,?_⟩
  filter_upwards [he] with z hz
  rw [hz]
  by_cases h : f z = 0
  · simp [h]
  simp [ink,hc z h]

end Ngon.Six.Views
