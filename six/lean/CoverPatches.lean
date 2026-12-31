import Patch

/-!
# From local tests to finite Boolean partitions

An open square refines each neighbourhood. Use a finite subcover,
then give each point to the first square containing it.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Complex
open OddFour (Rule Form)

theorem refine_box {V : Set ℂ} (hv : IsOpen V) {x : ℂ} (hx : x ∈ V) :
    ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ Cut W := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hv _ hx
  let W := {z : ℂ | |(z-x).re| < r/2 ∧ |(z-x).im| < r/2}
  have ho : IsOpen W :=
    (isOpen_lt ((continuous_re.comp (continuous_id.sub (continuous_const (y := x)))).abs)
        (continuous_const (y := r/2))).inter
      (isOpen_lt ((continuous_im.comp (continuous_id.sub (continuous_const (y := x)))).abs)
        (continuous_const (y := r/2)))
  have tc {f : ℂ → ℝ} (hf : Form f) : Rule fun z => |f z| < r/2 := by
    have ha := Rule.lt (hf.sub (.const (-(r/2))))
    have hb := Rule.lt ((Form.const (r/2)).sub hf)
    exact (ha.both hb).congr (fun z => by simp only [abs_lt,sub_pos])
  refine ⟨W,ho,by simp [W,hr],?_,(tc (Form.re.sub (.const x.re))).both
    (tc (Form.im.sub (.const x.im)))⟩
  rintro y ⟨hy,hz⟩
  apply h
  rw [Metric.mem_ball,dist_eq_norm]
  exact (norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

theorem compact_patches {F : Set ℂ} (hf : IsCompact F) {Q : Set ℂ → Prop}
    (hz : Q ∅) (hadd : ∀ U V, Q (U ∩ V) → Q (U \ V) → Q U)
    (hl : ∀ x ∈ F, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧
      ∀ U ⊆ V, Cut U → U ⊆ F → Q U) :
    ∀ U ⊆ F, Cut U → Q U := by
  classical
  have hbox (x : F) : ∃ W : Set ℂ, IsOpen W ∧ x.val ∈ W ∧ Cut W ∧
      ∀ U ⊆ W, Cut U → U ⊆ F → Q U := by
    obtain ⟨V,hv,hx,h⟩ := hl x x.property
    obtain ⟨W,hw,hy,hs,hc⟩ := refine_box hv hx
    exact ⟨W,hw,hy,hc,fun U hu => h U (hu.trans hs)⟩
  choose W hw hx hc ht using hbox
  obtain ⟨s,hs⟩ := hf.elim_finite_subcover W hw
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  suffices ∀ t : Finset F, ∀ U ⊆ F, Cut U → U ⊆ ⋃ i ∈ t, W i → Q U from
    fun U hu h => this s U hu h (hu.trans hs)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro U _ _ h
    have he : U = ∅ := by simpa using h
    rwa [he]
  | @insert i t _ ih =>
    intro U hu h hv
    refine hadd U (W i) (ht i _ inter_subset_right (h.inter (hc i))
      (inter_subset_left.trans hu)) (ih _ (sdiff_subset.trans hu) (h.diff (hc i)) ?_)
    intro x h'
    have hh := hv h'.1
    simp only [Finset.set_biUnion_insert] at hh
    exact hh.resolve_left h'.2

end Ngon.Six.Transport
