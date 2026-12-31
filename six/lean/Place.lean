import RootDeck
import Tiling

/-!
# Viewing a polygonal tiling in every direction in the finite family
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Kernel Set Complex
open scoped ComplexConjugate

variable {G ι : Type*} [CommGroup G] {K : Subfield ℂ}
variable (R : Rot K G) (c : ℂ) (D : Plan G ι)

def place (i : ι) (x : ℂ) :=
  firstFlip c (D.rev i) (D.b i + R.val (D.A i) * x)

theorem face_norm (hc : ‖c‖ = 1) (y : Bool × G) : ‖facing R c y‖ = 1 := by
  obtain ⟨_|_,z⟩ := y <;> simp [facing, R.norm, hc]

def faceUnit (hc : ‖c‖ = 1) (y : Bool × G) : Circle :=
  ⟨facing R c y, mem_sphere_zero_iff_norm.mpr (face_norm R c hc y)⟩

def camera (hc : ‖c‖ = 1) (y : Bool × G) : Iso :=
  (if y.1 then conjLIE.toIsometryEquiv else IsometryEquiv.refl ℂ).trans
    (rotation (faceUnit R c hc y)).toIsometryEquiv

theorem camera_apply (hc : ‖c‖ = 1) (y : Bool × G) :
    ⇑(camera R c hc y) = see R c y := by
  funext x
  obtain ⟨_|_,z⟩ := y
  · rfl
  · change R.val z * c * conj x = R.val z * (c * conj x)
    rw [mul_assoc]

theorem camera_frame (hc : ‖c‖ = 1) (y : Bool × G) (n : ℕ) :
    camera R c hc y '' frame n 1 = frame n (facing R c y) := by
  have hh : camera R c hc y '' frame n 1 =
      turn (faceUnit R c hc y) (reflect y.1 (frame n 1)) := by
    obtain ⟨_|_,z⟩ := y
    · rfl
    · simp only [reflect, ite_true, turn, RegThree.flip, image_image]
      rfl
  rw [hh, show reflect y.1 (frame n 1) = frame n 1 by
    unfold reflect; split <;> simp, turn_frame]
  rfl

theorem camera_step (hc : ‖c‖ = 1) (y : Bool × G) (i : ι) (x : ℂ) :
    see R c y (place R c D i x) =
      (moves R c D).shift i y + see R c ((moves R c D).step i y) x := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  have h : conj c = c⁻¹ := (Complex.inv_eq_conj hc).symm
  obtain ⟨_|_,z⟩ := y <;> cases hr : D.rev i <;>
    simp [see, place, moves, firstFlip, nextView, hr, R.star, h] <;>
    field_simp

theorem camera_place (hc : ‖c‖ = 1) (y : Bool × G) (i : ι) (P : Set ℂ) :
    camera R c hc y '' (place R c D i '' P) = shift ((moves R c D).shift i y)
      (camera R c hc ((moves R c D).step i y) '' P) := by
  simp only [shift, camera_apply, image_image, camera_step R c D hc]

variable [Fintype ι] {D R c} {P : Set ℂ} {n : ℕ}

theorem view_rows (hn : 5 ≤ n) (hc : ‖c‖ = 1)
    (ht : (interior (frame n 1)).Nonempty) (hp : Region P)
    (h : Tiling (frame n 1) (fun i => place R c D i '' P)) :
    ∃ F : ℕ → Bool × G → Mass, ∀ j y,
      op (moves R c D) (F j) y = row n (root n) 0 j (facing R c y) := by
  let U := fun y => camera R c hc y '' P
  refine ⟨fun j y => tips (U y) (rayDir n j), fun j y => ?_⟩
  have hy := h.image (camera R c hc y)
  simp only [camera_frame, camera_place] at hy
  have hb : Body (frame n (facing R c y)) := frame_body (by omega) ht (faceUnit R c hc y)
  exact Tiling.equations (P := fun i => U ((moves R c D).step i y)) hn
    (face_norm R c hc y) hb (fun i => (moves R c D).shift i y)
    (fun i => hp.image _) hy j

theorem view_solution {q : ℕ} {D : Plan (Spin q) ι} (hn : 5 ≤ n) (hq : 0 < q)
    (hg : Nat.Coprime q n) (hc : ‖c‖ = 1) (ha : aligned q n c)
    (ht : (interior (frame n 1)).Nonempty) (hp : Region P)
    (h : Tiling (frame n 1) (fun i => place (rotations hq) c D i '' P)) :
    Solves (moves (rotations hq) c D) (root n) (target (decide (c^n = 1)))
      (fun y => hit n (-(facing (rotations hq) c y)) 0) := by
  obtain ⟨F,hF⟩ := view_rows hn hc ht hp h
  refine ⟨F, fun j => ?_⟩
  funext y
  rw [hF, row, mul_zero, hits hq hg ha]
  rfl

end Ngon.Six.Views
