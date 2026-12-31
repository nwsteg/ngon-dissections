import TileGroup

/-!
# A generic direction for the fundamental sector

The n rotations and their mirrors are distinct. A linear functional
can distinguish them as functions. Away from finitely many lines it
then orders all the points in the orbit strictly.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory
open RegThree (Iso Region)
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)
open Views (mirror revolve)
open Transport (circle primitive)

open Filter

variable {n : ℕ}

theorem slope_separates {i j : Index n} (hne : i ≠ j) :
    ∀ᶠ u in residual ℂ, ∃ z, phase u (tile i z) ≠ phase u (tile j z) := by
  have hh : ∃ z, tile i z ≠ tile j z := by
    by_contra! he
    exact hne (tile_faithful he)
  obtain ⟨z,hz⟩ := hh
  let p := tile i z - tile j z
  have hp : p ≠ 0 := sub_ne_zero.mpr hz
  have ha := Views.avoids (phase_form p)
    ⟨p⁻¹,by rw [phase,inv_mul_cancel₀ hp,one_re]; norm_num⟩
  filter_upwards [ha] with u hu
  refine ⟨z,fun he => hu ?_⟩
  unfold phase p
  rw [mul_comm,sub_mul,sub_re]
  exact sub_eq_zero.mpr he

def Generic (n : ℕ) (u : ℂ) :=
  ∀ᶠ z in residual ℂ, Function.Injective (fun i : Index n => phase u (tile i z))

theorem direction (n : ℕ) : ∃ u, Generic n u := by
  have hd : ∀ᶠ u in residual ℂ, ∀ i j : Index n, i ≠ j →
      ∃ z, phase u (tile i z) ≠ phase u (tile j z) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (slope_separates he).mono fun _ h _ => h
  obtain ⟨u,hu⟩ := (dense_of_mem_residual hd).nonempty
  refine ⟨u,?_⟩
  have hh : ∀ᶠ z in residual ℂ, ∀ i j : Index n,
      phase u (tile i z) = phase u (tile j z) → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    obtain ⟨z,hz⟩ := hu i j he
    have hf := ((phase_form u).comp (Views.iso_flat (tile i))).sub
      ((phase_form u).comp (Views.iso_flat (tile j)))
    have ht := Views.avoids hf ⟨z,sub_ne_zero.mpr hz⟩
    exact ht.mono fun _ hw heq => (hw (sub_eq_zero.mpr heq)).elim
  exact hh.mono fun _ hz _ _ he => hz _ _ he

def sectorSet (P : Set ℂ) (n : ℕ) (u : ℂ) :=
  {z ∈ P | ∀ i : Index n, (∃ w, tile i w ≠ w) → phase u z < phase u (tile i z)}

variable {P : Set ℂ} {u z w : ℂ}

theorem tested (n : ℕ) (u : ℂ) (h : Cut P) : Cut (sectorSet P n u) := by
  have hh (i : Index n) := ((phase_form u).comp (Views.iso_flat (tile i))).sub (phase_form u)
  exact h.both (Rule.every fun i =>
    (Rule.const _).implies ((Rule.lt (hh i)).congr (fun _ => sub_pos)))

theorem sector_convex (n : ℕ) (u : ℂ) (h : Convex ℝ P) : Convex ℝ (sectorSet P n u) := by
  rintro z ⟨hz,h₁⟩ w ⟨hw,h₂⟩ a b ha hb he
  refine ⟨h hz hw ha hb he,fun i hi => sub_pos.mp ?_⟩
  have hh := ((phase_form u).comp (Views.iso_flat (tile i))).sub (phase_form u)
  exact Seven.convex_gt hh (show z ∈ _ from sub_pos.mpr (h₁ i hi))
    (show w ∈ _ from sub_pos.mpr (h₂ i hi)) ha hb he

theorem same_sector {i j : Index n} (hz : z ∈ sectorSet P n u)
    (hw : w ∈ sectorSet P n u) (he : tile i z = tile j w) : i = j := by
  have ht : ∀ {a b : Index n} {x y : ℂ}, a ≠ b → x ∈ sectorSet P n u →
      tile a x = tile b y → phase u x < phase u y := by
    intro a b x y hab hx hxy
    obtain ⟨k,hk⟩ := inverse_tile b
    obtain ⟨l,hl⟩ := combine_tiles k a
    have hn : ∃ v, tile l v ≠ v := by
      by_contra! h
      apply hab
      apply tile_faithful
      intro v
      have hh := hl v
      rw [hk,h] at hh
      exact (tile b).symm_apply_eq.mp hh
    have hh := hx.2 l hn
    rwa [← hl,hk,hxy,IsometryEquiv.symm_apply_apply] at hh
  by_contra hn
  exact (ht hn hz he).not_ge (ht (Ne.symm hn) hw he.symm).le

end Ngon.Six.Many
