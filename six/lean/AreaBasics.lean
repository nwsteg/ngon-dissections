import Separation
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Area under isometries and homotheties
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal

def area (U : Set ℂ) : ℝ := volume.real U

variable {U V : Set ℂ}

theorem preserves (m : Iso) : MeasurePreserving m volume volume := by
  have h := (measurePreserving_add_right volume (m 0)).comp
    m.toRealLinearIsometryEquiv.measurePreserving
  simpa only [Function.comp_def,IsometryEquiv.toRealLinearIsometryEquiv_apply,
    sub_add_cancel] using h

theorem iso_image (m : Iso) (U : Set ℂ) : m '' U = m.symm ⁻¹' U :=
  m.toEquiv.image_eq_preimage_symm U

theorem iso_measurable (m : Iso) (h : MeasurableSet U) : MeasurableSet (m '' U) := by
  rw [iso_image]
  exact h.preimage m.symm.continuous.measurable

theorem iso_volume (m : Iso) (h : MeasurableSet U) : volume (m '' U) = volume U := by
  rw [iso_image]
  exact (preserves m.symm).measure_preimage h.nullMeasurableSet

theorem iso_area (m : Iso) (h : MeasurableSet U) : area (m '' U) = area U := by
  rw [area,area,measureReal_def,measureReal_def,iso_volume _ h]

theorem iso_back (m : Iso) (h : MeasurableSet U) : volume (m ⁻¹' U) = volume U :=
  (preserves m).measure_preimage h.nullMeasurableSet

theorem scale_area (U : Set ℂ) (t : ℝ) : area (t • U) = t^2 * area U := by
  simp only [area,measureReal_def,Measure.addHaar_smul,Complex.finrank_real_complex,
    abs_of_nonneg (sq_nonneg t),ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg t)]

theorem compact_P : IsCompact P := (Transport.regular (by decide : 7 ≤ 7)).compact
theorem meas_P : MeasurableSet P := compact_P.measurableSet
theorem finite_P : volume P ≠ ⊤ := compact_P.measure_lt_top.ne
theorem finite_sub (h : U ⊆ P) : volume U ≠ ⊤ :=
  ((measure_mono h).trans_lt compact_P.measure_lt_top).ne

theorem positive_P : 0 < area P := by
  have he : ball (0:ℂ) (1/2) ⊆ P := by
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    exact Transport.disk_in_body (by decide) (by linarith)
  exact ENNReal.toReal_pos ((measure_ball_pos volume _ (by norm_num)).trans_le
    (measure_mono he)).ne' finite_P

theorem area_le (h : U ⊆ V) (hf : volume V ≠ ⊤) : area U ≤ area V :=
  measureReal_mono h hf

theorem area_pos (h : IsOpen U) (hne : U.Nonempty) (hf : volume U ≠ ⊤) :
    0 < area U := ENNReal.toReal_pos (h.measure_pos volume hne).ne' hf

theorem area_union_le (U V : Set ℂ) : area (U ∪ V) ≤ area U + area V :=
  measureReal_union_le _ _

theorem area_diff (h : U ⊆ V) (hm : MeasurableSet U) (hf : volume V ≠ ⊤) :
    area (V \ U) = area V - area U :=
  measureReal_sdiff h hm hf

theorem area_mono_P (h : U ⊆ V) (hv : V ⊆ P) : area U ≤ area V :=
  area_le h (finite_sub hv)

theorem area_zero (h : volume U = 0) : area U = 0 := by simp [area,measureReal_def,h]

def rect (x y : ℝ) (u v : ℝ) := {z : ℂ | z.re ∈ Ioo x y ∧ z.im ∈ Ioo u v}

theorem measurable_rect (x y u v : ℝ) : MeasurableSet (rect x y u v) := by
  exact (measurableSet_Ioo.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ioo.preimage Complex.continuous_im.measurable)

theorem rect_area {x y u v : ℝ} (hx : x ≤ y) (hu : u ≤ v) :
    area (rect x y u v) = (y-x) * (v-u) := by
  have h : volume (rect x y u v) = volume (Ioo x y ×ˢ Ioo u v) :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet)
  rw [area,measureReal_def,h]
  change ((volume.prod volume).real (Ioo x y ×ˢ Ioo u v)) = _
  rw [measureReal_prod_prod,Real.volume_real_Ioo,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hu)]

end Ngon.Six.Seven
