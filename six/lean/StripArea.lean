import AreaBasics

/-!
# The area excluded by the three-point test

An open rectangle of width d/10 and height 1/2 fits in the test
strip after one symmetry of the heptagon. At least one of each pair
of outer points must be missed.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal

def a : ℝ := Real.sin (alpha 7)

theorem a_large : 2/5 < a := by
  let x := alpha 7
  have hx : 44/100 < x := by norm_num [x,alpha]; linarith [Real.pi_gt_d2]
  have hx' : x ≤ 45/100 := by norm_num [x,alpha]; linarith [Real.pi_lt_d2]
  have hh := Real.sin_bound (x := x) (by rw [abs_of_pos (by linarith : 0 < x)]; linarith)
  rw [abs_of_pos (by linarith : 0 < x)] at hh
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ x) hx' 3
  have h₅ := pow_le_pow_left₀ (by linarith : 0 ≤ x) hx' 5
  change 2/5 < Real.sin x
  linarith [(abs_le.mp hh).1]

theorem third_im : (D^3).im = a := by
  rw [D,OddFour.root_pow,exp_ofReal_mul_I_im,a,← Real.sin_pi_sub (alpha 7)]
  congr 1
  norm_num [alpha]
  ring

theorem fourth_im : (D^4).im = -a := by
  rw [D_four,neg_im,circle,exp_ofReal_mul_I_im]; rfl

def box (d : ℝ) :=
  rect ((1-d/10)*G - d/20) ((1-d/10)*G + d/20) (-1/4) (1/4)

def spin : Iso := Views.revolve 0 (angle 7)

theorem spin_at (x : ℂ) : spin x = D*x := by
  change arc 0 (angle 7) x = _
  rw [arc,D_eq,zero_add,sub_zero]

variable {d : ℝ} {x : ℂ}

theorem area_box (hd : 0 < d) : area (spin ⁻¹' box d) = d/20 := by
  have hm : MeasurableSet (box d) := measurable_rect ..
  rw [area,measureReal_def,iso_back _ hm]
  change area (rect _ _ _ _) = _
  rw [rect_area (by linarith) (by norm_num)]
  ring

theorem in_band (hd : 0 < d) (hs : d ≤ 1/10) (hx : x ∈ spin ⁻¹' box d) : Band d x := by
  rw [mem_preimage,spin_at] at hx
  obtain ⟨⟨hl,hr⟩,⟨hb,ht⟩⟩ := hx
  have ha := a_large
  have ha' : 0 < a := by linarith
  let t := (D*x).im/a
  have h₁ : -5/8 < t := (lt_div_iff₀ ha').mpr (by linarith)
  have h₂ : t < 5/8 := (div_lt_iff₀ ha').mpr (by linarith)
  let u := (1-d/10+t)/2
  let v := (1-d/10-t)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : d ≤ v := by unfold v; linarith
  have hsum : u+v = 1-d/10 := by unfold u v; ring
  have hdiff : (u-v)*a = (D*x).im := by
    rw [show u-v = t by unfold u v; ring]
    exact div_mul_cancel₀ _ ha'.ne'
  refine ⟨u,v,hu,hv,hsum,?_⟩
  let e := (D*x).re - (1-d/10)*G
  have h : D*(x-(u*D^2+v*D^3)) = (e:ℂ) := by
    rw [show D*(x-(u*D^2+v*D^3)) = D*x - (u*D^3+v*D^4) by ring]
    apply Complex.ext
    · simp only [sub_re,add_re,mul_re (u:ℂ),mul_re (v:ℂ),ofReal_re,ofReal_im,zero_mul,
        sub_zero,fourth]
      rw [← G]
      unfold e
      rw [← hsum,add_mul]
    · simp only [sub_im,add_im,mul_im (u:ℂ),mul_im (v:ℂ),ofReal_re,ofReal_im,zero_mul,
        add_zero,third_im,fourth_im]
      linarith only [hdiff]
  rw [← one_mul ‖_‖,← unit,← norm_mul,h,norm_real,Real.norm_eq_abs]
  exact abs_lt.mpr (by unfold e; constructor <;> linarith)

theorem gap {U : Set ℂ} (hd : 0 < d) (hs : d ≤ 1/10) (hm : MeasurableSet U)
    (h : ∀ x, Band d x → x ∈ U → turn (-d) (turn d x) ∉ U) :
    d/40 ≤ area (P \ U) := by
  let V := P \ U
  let m := (turn d).trans (turn (-d))
  have hv : MeasurableSet V := meas_P.diff hm
  have hv' : volume V ≠ ⊤ := finite_sub sdiff_subset
  have he : volume (m ⁻¹' V) = volume V := iso_back _ hv
  have hu : spin ⁻¹' box d ⊆ V ∪ (m ⁻¹' V) := by
    intro x hx
    have hb := in_band hd hs hx
    obtain ⟨hx',_,hz,_⟩ := hb.inside hd (y := turn d x) (z := m x) rfl rfl
    by_cases hw : x ∈ U
    · exact Or.inr ⟨hz,h x hb hw⟩
    · exact Or.inl ⟨hx',hw⟩
  have hf : volume (V ∪ (m ⁻¹' V)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_union_le _ _) (by
      rw [he]
      exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hv',lt_top_iff_ne_top.mpr hv'⟩)).ne
  have hh := (area_le hu hf).trans (area_union_le _ _)
  rw [area_box hd,show area (m ⁻¹' V) = area V by rw [area,area,measureReal_def,measureReal_def,he]] at hh
  change d/40 ≤ area V
  linarith

end Ngon.Six.Seven
