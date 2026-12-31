import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An inward direction with two fixed centres

A disk suffices for the test. This avoids any enumeration of sides and
vertices. The plane is normalized to circumradius one.
-/
noncomputable section
namespace Ngon.Six.Transport
open Complex
open scoped ComplexConjugate

def centre (b : ℝ) : ℂ := ⟨47/100,b⟩
def Allowed (b : ℝ) := 749/1000 ≤ b ∧ b ≤ 750/1000

private theorem linear_bound {x y : ℝ} (h : x^2 + y^2 ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hb : x^2 + y^2 ≤ a^2) : x^2 + y^2 ≤ a := by
  have hh : 0 ≤ x^2 + y^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hh]

private theorem upper {x y b : ℝ} (h : x^2 + y^2 ≤ 1) (hp : 0 < x^2 + y^2)
    (hy : 0 ≤ y) (hb : Allowed b) :
    ∃ u : ℝ, (u = b ∨ u = -b) ∧
      441*(x^2 + y^2 - 47/100*x - u*y) + 23*(x^2+y^2) < 898 * (47/100*y - u*x) := by
  obtain ⟨hb₁,hb₂⟩ := hb
  by_cases hx : x ≤ 0
  · refine ⟨b,.inl rfl,?_⟩
    have hq := linear_bound h (a := y-x) (by linarith)
      (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy])
    linarith [mul_le_mul_of_nonpos_right hb₁ hx, mul_le_mul_of_nonneg_right hb₁ hy]
  by_cases hxy : 2*x ≤ y
  · refine ⟨b,.inl rfl,?_⟩
    have hq := linear_bound h (a := 11181/10000*y) (by linarith)
      (by nlinarith [sq_le_sq₀ (show 0 ≤ 2*x by linarith) hy |>.mpr hxy])
    linarith [mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ b),mul_le_mul_of_nonneg_right hb₂ hy, mul_le_mul_of_nonneg_right hb₂ (le_of_not_ge hx),
      mul_le_mul_of_nonneg_right hb₁ hy]
  · refine ⟨-b,.inr rfl,?_⟩
    have hq := linear_bound h (a := x + 5/8*y) (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hxy) hy])
    linarith [mul_le_mul_of_nonneg_right hb₁ (le_of_not_ge hx),
      mul_le_mul_of_nonneg_right hb₂ hy]

private theorem either {x y b : ℝ} (h : x^2 + y^2 ≤ 1) (hp : 0 < x^2 + y^2)
    (hb : Allowed b) :
    ∃ u : ℝ, (u = b ∨ u = -b) ∧
      441*(x^2 + y^2 - 47/100*x - u*y) + 23*(x^2+y^2) < 898 * |47/100*y - u*x| := by
  by_cases hy : 0 ≤ y
  · obtain ⟨u,hu,hh⟩ := upper h hp hy hb
    exact ⟨u,hu,by linarith [le_abs_self (47/100*y-u*x)]⟩
  · obtain ⟨u,hu,hh⟩ := upper (x := x) (y := -y) (by nlinarith) (by nlinarith)
      (by linarith) hb
    refine ⟨-u,?_,?_⟩
    · rcases hu with rfl|hu <;> simp [*]
    · linarith [neg_le_abs (47/100*y - -u*x)]

theorem centre_norm {b : ℝ} (hb : Allowed b) {u : ℝ} (hu : u = b ∨ u = -b) :
    ‖centre u‖ < 886/1000 := by
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 886/1000)).mp
  rw [Complex.sq_norm, normSq_apply]
  obtain ⟨h₁,h₂⟩ := hb
  rcases hu with rfl|hu <;> simp only [centre] <;> nlinarith


private theorem projection {p a : ℂ} (ha : ‖a‖ < ‖p‖) (hp : ‖p‖ ≤ 1)
    (h : 441*(p * conj (p-a)).re + 23*‖p‖^2 < 898 * |(p * conj (p-a)).im|) :
    ∃ t : ℝ, 22/100 < |t| ∧
      ‖p + (t : ℂ) * I * (p-a)‖ + |t| *(23/1000) ≤ 898/1000 := by
  let z := p-a
  let d := (p * conj z).re
  let w := (p * conj z).im
  let l := normSq z
  let r := normSq p
  have hr : 0 < r := by
    unfold r
    rw [normSq_eq_norm_sq]
    exact sq_pos_of_pos ((norm_nonneg _).trans_lt ha)
  have hr' : r ≤ 1 := by
    unfold r
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg p]
  have hl : l ≤ 4*r := by
    have ht := norm_sub_le p a
    unfold l r
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq]
    have ht' : ‖z‖ ≤ 2 * ‖p‖ := by unfold z; linarith
    nlinarith [(sq_le_sq₀ (norm_nonneg z) (by positivity)).mpr ht']
  have hd : 0 < d := by
    have ht := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ha
    have h₀ := normSq_nonneg z
    simp only [Complex.sq_norm,normSq_apply,z,sub_re,sub_im] at ht h₀
    simp only [d,z,sub_re,sub_im,mul_re,conj_re,conj_im]
    linarith
  rw [Complex.sq_norm] at h
  change 441*d + 23*r < 898 * |w| at h
  let D := |w| + 2*d
  have hD : 0 < D := by unfold D; positivity
  have hg : d^2 + w^2 = r * l := by
    unfold r l
    rw [← normSq_conj z, ← map_mul]
    simp only [d,w,normSq_apply,sq]
  have hb : D^2 ≤ 20*r^2 := by
    have hsq : |w|^2 = w^2 := sq_abs _
    unfold D
    linarith only [hg,hsq,sq_nonneg (2*|w| - d),mul_le_mul_of_nonneg_left hl hr.le]
  have he : 22/100 < r/D := by
    rw [lt_div_iff₀ hD]
    apply (sq_lt_sq₀ (by positivity) hr.le).mp
    linarith only [hb,sq_pos_of_pos hr]
  let u := r/D
  have hu : 0 < u := by unfold u; positivity
  have ht : u*D = r := div_mul_cancel₀ _ hD.ne'
  have hh : u*(898*|w| - 441*d) > u*(23*r) :=
    mul_lt_mul_of_pos_left (by linarith) hu
  have hd' : 2237/1000 * (u*d) ≤ r*(898/1000 - u*(23/1000)) := by
    unfold D at ht
    linarith
  obtain ⟨t,h₁,h₂⟩ : ∃ t : ℝ, |t| = u ∧ t*w = -(u*|w|) := by
    rcases le_total w 0 with hw|hw
    · exact ⟨u,abs_of_pos hu,by rw [abs_of_nonpos hw]; ring⟩
    · exact ⟨-u,by simp [abs_of_pos hu],by rw [abs_of_nonneg hw]; ring⟩
  refine ⟨t,h₁.symm ▸ he,?_⟩
  let Y := p + (t : ℂ)*I*z
  have hm : Y * conj p = (r : ℂ) + (t : ℂ)*I*conj (p*conj z) := by
    rw [map_mul,starRingEnd_self_apply]
    unfold Y r
    rw [add_mul,mul_conj]
    ring
  have hy : normSq Y * r = 5*(u*d)^2 := by
    unfold r
    rw [← normSq_conj p,← map_mul,hm]
    have h₃ : r + t*w = 2*(u*d) := by
      unfold D at ht
      linarith
    have h₄ : t^2 = u^2 := by rw [← h₁,sq_abs]
    simp only [normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
      conj_re,conj_im,show (p * conj z).re = d from rfl,show (p * conj z).im = w from rfl,
      mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one,neg_neg,mul_neg,zero_sub,neg_zero]
    change (r + t*w)*(r + t*w) + t*d*(t*d) = _
    rw [h₃]
    linear_combination d^2 * h₄
  rw [h₁,← le_sub_iff_add_le]
  let e := 898/1000 - u*(23/1000)
  have hne : 0 < e := pos_of_mul_pos_right ((by positivity : 0 < 2237/1000*(u*d)).trans_le hd') hr.le
  change ‖Y‖ ≤ e
  apply (sq_le_sq₀ (norm_nonneg _) hne.le).mp
  rw [Complex.sq_norm]
  apply le_of_mul_le_mul_right _ hr
  rw [hy]
  calc
    _ ≤ (2237/1000*(u*d))^2 := by linarith only [sq_nonneg (u*d)]
    _ ≤ (r*e)^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hd'
    _ ≤ e^2 * r := by
      rw [mul_pow,mul_comm (r^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem tangent {b : ℝ} (hb : Allowed b) {p : ℂ} (hp : ‖p‖ ≤ 1) (ho : 893/1000 ≤ ‖p‖) :
    ∃ u : ℝ, (u = b ∨ u = -b) ∧
      ∃ t : ℝ, 22/100 < |t| ∧ ‖p + (t : ℂ)*I*(p-centre u)‖ + |t| *(23/1000) ≤ 898/1000 := by
  have h : p.re ^ 2 + p.im ^ 2 = ‖p‖^2 := by
    rw [Complex.sq_norm, normSq_apply, sq, sq]
  obtain ⟨u,hu,hm⟩ := either (x := p.re) (y := p.im)
    (by nlinarith [norm_nonneg p]) (by nlinarith) hb
  refine ⟨u,hu,projection ((centre_norm hb hu).trans_le (by linarith)) hp ?_⟩
  rw [show (p * conj (p-centre u)).im = -(47/100*p.im-u*p.re) by
    simp [centre]; ring, abs_neg]
  simp only [mul_re, conj_re, conj_im, sub_re, sub_im, centre]
  linarith

end Ngon.Six.Transport
