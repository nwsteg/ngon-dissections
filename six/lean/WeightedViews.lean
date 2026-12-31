import ResidualCuts

/-!
# Obtaining all the endpoint equations from a signed count
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Kernel Set Filter
open Transport (ink)
open scoped Classical

variable {n q : ℕ} {ι G : Type*} [Fintype ι] [CommGroup G] {K : Subfield ℂ}
variable {R : Rot K G} {c : ℂ} {D : Plan G ι} {g : ι → Iso} {f : ℂ → ℤ}

def Counts (n : ℕ) (g : ι → Iso) (f : ℂ → ℤ) :=
  ∀ᶠ z in residual ℂ, ∑ i, f ((g i).symm z) = ink (frame n 1) z

theorem Counts.change (h : Counts n g f) {p : ℂ → ℤ} (he : p =ᶠ[residual ℂ] f) :
    Counts n g p := by
  have hh : ∀ᶠ z in residual ℂ, ∀ i, p ((g i).symm z) = f ((g i).symm z) :=
    eventually_all.mpr fun i => generic_transform (g i).symm (p := fun z => p z = f z) he
  filter_upwards [hh,h] with z hz h'
  exact (Finset.sum_congr rfl (fun i _ => hz i)).trans h'

theorem Counts.adjust (h : Counts n g f) (u : ι) :
    Counts n (fun i => (g u).symm.trans (g i)) (fun z => f ((g u).symm z)) := by
  filter_upwards [h] with z hz
  simpa only [IsometryEquiv.symm_trans_apply,IsometryEquiv.symm_symm,
    IsometryEquiv.symm_apply_apply] using hz

omit [Fintype ι] in
theorem viewed_back (hc : ‖c‖ = 1) (he : ∀ i, ⇑(g i) = place R c D i)
    (y : Bool × G) (i : ι) (z : ℂ) :
    (g i).symm ((camera R c hc y).symm z) =
      (camera R c hc ((moves R c D).step i y)).symm (z - (moves R c D).shift i y) := by
  apply (camera R c hc ((moves R c D).step i y)).injective
  rw [IsometryEquiv.apply_symm_apply]
  have hh := camera_step R c D hc y i ((g i).symm ((camera R c hc y).symm z))
  rw [← he,IsometryEquiv.apply_symm_apply,← camera_apply R c hc y,
      IsometryEquiv.apply_symm_apply] at hh
  rw [camera_apply]
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hh.symm))

theorem Counts.view (h : Counts n g f) (hc : ‖c‖ = 1) (he : ∀ i, ⇑(g i) = place R c D i)
    (y : Bool × G) :
    Dense {z | ∑ i, f ((camera R c hc ((moves R c D).step i y)).symm
      (z - (moves R c D).shift i y)) = ink (frame n (facing R c y)) z} := by
  apply dense_of_mem_residual
  have hh := generic_transform (camera R c hc y).symm
    (p := fun z => ∑ i, f ((g i).symm z) = ink (frame n 1) z) h
  filter_upwards [hh] with z hz
  simp only [viewed_back hc he] at hz
  rw [← camera_frame R c hc y,
    Transport.ink_image (camera R c hc y).symm_apply_apply (camera R c hc y).apply_symm_apply]
  exact hz

theorem Counts.rows (h : Counts n g f) (hn : 5 ≤ n) (hc : ‖c‖ = 1)
    (he : ∀ i, ⇑(g i) = place R c D i)
    (ht : (interior (frame n 1)).Nonempty) (hf : LinearRegions f) :
    ∃ F : ℕ → Bool × G → Mass, ∀ j y,
      op (moves R c D) (F j) y = row n (root n) 0 j (facing R c y) := by
  choose F hF using fun j y => (hf.view (camera R c hc y)).shifted (rayDir_ne hn j)
  refine ⟨F,fun j y => ?_⟩
  let M := moves R c D
  let a := fun i z => f ((camera R c hc (M.step i y)).symm (z - M.shift i y))
  let b := fun i => X (M.shift i y) * F j (M.step i y)
  have hl := Edges.sum Finset.univ a b (d := rayDir n j)
    (fun i => hF j (M.step i y) (M.shift i y))
  apply hl.equal (frame_edges hn ht (faceUnit R c hc y) j)
  simp only [Finset.sum_apply]
  exact h.view hc he y

theorem Counts.solution {D : Plan (Spin q) ι} (h : Counts n g f) (hn : 5 ≤ n) (hq : 0 < q)
    (hg : Nat.Coprime q n) (hc : ‖c‖ = 1) (ha : aligned q n c)
    (he : ∀ i, ⇑(g i) = place (rotations hq) c D i)
    (ht : (interior (frame n 1)).Nonempty) (hf : LinearRegions f) :
    Solves (moves (rotations hq) c D) (root n) (target (decide (c^n = 1)))
      (fun y => hit n (-(facing (rotations hq) c y)) 0) := by
  obtain ⟨F,hF⟩ := h.rows hn hc he ht hf
  refine ⟨F,fun j => ?_⟩
  funext y
  rw [hF,row,mul_zero,hits hq hg ha]
  rfl

end Ngon.Six.Views
