import Grouping

/-!
# Six congruent positive pieces with a lower bound on coverage
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal
open Transport (Cut)
open OddFour (Form Rule)
open scoped Classical

open Transport.Tight (O)
open Views (Slots)

def gathered (d : ℝ) (U : Set ℂ) := occupied (part d) U

def allparts (b : ℝ) (i : Slots × Packet) :=
  (part (delta b) i.2).trans (moves b i.1)

variable {U : Set ℂ} {b t r : ℝ} {c : ℂ}

theorem gathered_cut (h : Cut U) (d : ℝ) : Cut (gathered d U) :=
  cut_iUnion fun i => Transport.Tight.cut_image h (part d i)

theorem Pack.bypart (h : Pack (cell (delta b)) U) :
    Pack (allparts b) U := by
  refine ⟨h.measurable,?_,disjoint_by_points ?_⟩
  · rintro ⟨i,p⟩ _ ⟨x,hx,rfl⟩
    exact h.inside (route i p) ⟨x,hx,(part_at b i p x).symm⟩
  rintro ⟨i,p⟩ ⟨k,q⟩ x y hx hy he
  change moves b i (part (delta b) p x) = moves b k (part (delta b) q y) at he
  rw [part_at,part_at] at he
  obtain ⟨rfl,rfl⟩ := route_unique i k p q (h.only hx hy he)
  rfl

theorem Pack.in_six (h : Pack (cell (delta b)) U) :
    Pack (moves b) (gathered (delta b) U) := by
  refine ⟨MeasurableSet.iUnion (fun i => iso_measurable (part (delta b) i) h.measurable),
    ?_,disjoint_by_points ?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    obtain ⟨p,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact h.bypart.inside (i,p) ⟨y,hy,rfl⟩
  intro i k x y hx hy he
  obtain ⟨p,u,hu,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨q,v,hv,rfl⟩ := mem_iUnion.mp hy
  exact congrArg Prod.fst (h.bypart.only (i := (i,p)) (j := (k,q)) hu hv he)

theorem same_area (h : Pack (cell (delta b)) U) :
    6 * area (gathered (delta b) U) = 42 * area U := by
  have he : occupied (moves b) (gathered (delta b) U) = occupied (allparts b) U := by
    ext z
    simp only [gathered,occupied,mem_iUnion,mem_image,Prod.exists,allparts,
      IsometryEquiv.trans_apply]
    constructor
    · rintro ⟨s,i,_,⟨p,x,hx,rfl⟩,rfl⟩
      exact ⟨s,i,p,x,hx,rfl⟩
    · rintro ⟨s,i,p,x,hx,rfl⟩
      exact ⟨s,i,_,⟨p,x,hx,rfl⟩,rfl⟩
  rw [← show (Fintype.card Slots:ℝ) = 6 by norm_num [Views.slots_card],
    ← h.in_six.area_eq,he,h.bypart.area_eq,Fintype.card_prod,Views.slots_card,packet_card]
  norm_num

def prototype (b : ℝ) (c : ℂ) (t : ℝ) (a : Fin 3) :=
  gathered (delta b) (stripe (delta b) (shrink c t) a)

theorem Room.good (h : Room (delta b) c r t) :
    ∃ a, Cut (prototype b c t a) ∧ Pack (moves b) (prototype b c t a) ∧
      (1-t)^2 * area P ≤ 6 * area (prototype b c t a) := by
  obtain ⟨a,ha⟩ := stripe_large (delta b) (shrink c t)
  refine ⟨a,gathered_cut (stripe_cut h.positive h.subset (shrink_cut c h.upper) _) _,
    (h.packs a).in_six,?_⟩
  rw [prototype,same_area (h.packs a)]
  rw [shrink_size] at ha
  linarith [mul_le_mul_of_nonneg_left wedge_size (sq_nonneg (1-t))]

end Ngon.Six.Seven
