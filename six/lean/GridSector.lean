import GridBuilt
import CentredFill

/-!
# Triangular rows in each fundamental sector

A step of 1/(4r) suffices for a grid of 2r divisions. The two
directions are the radius and the median of a central triangle.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex Metric
open scoped ComplexConjugate Classical
open RegThree (Iso)
open OddFour (body alpha root Flat Form)
open Transport Transport.Tight
open Views (revolve)

open Pentagon RegularDissection RegularDissection.Blocks
open OddFour (vertex)
variable {n N r : ℕ} {b : ℝ}

theorem form (m : ℝ) {f : Plane → ℝ} (hf : Coordinate f) (i : Fin N) :
    Form (fun z => m * f (spin i (complexToPlane z))) := by
  simp only [spin_complex]
  exact Form.scale m (Form.comp (f := fun z => f (complexToPlane z))
    (u := fun z => root N ^ i.val * z) hf (Flat.id.mul _))

def grid (r : ℕ) (i : Fin N) : Axes where
  r z := (2*(r:ℝ)) * Wedge.u N (spin i (complexToPlane z))
  s z := (2*(r:ℝ)) * Wedge.v N (spin i (complexToPlane z))
  hr := form _ (Wedge.u_affine _) _
  hs := form _ (Wedge.v_affine _) _

theorem whole (hr : 0 < r) (i : Fin N) :
    big (Tight.offset (grid r i)) (2*r) = (Tight.offset (Transport.sector i)).tri := by
  ext z
  change z-O ∈ big (grid r i) (2*r) ↔ z-O ∈ (Transport.sector i).tri
  have hh : 0 < 2*(r:ℝ) := by positivity
  simp only [sector_iff,big,mem_ofPred_eq,grid,Nat.cast_mul,Nat.cast_ofNat,← mul_add,Wedge.uv,
    mul_nonneg_iff_of_pos_left hh]
  rw [show ∀ a : ℝ, 2*(r:ℝ)*a < 2*(r:ℝ) ↔ a < 1 from
    fun a => by simpa using (show 2*(r:ℝ)*a < 2*(r:ℝ)*1 ↔ a < 1 from mul_lt_mul_iff_right₀ hh)]

theorem acts (i : Fin N) (d : ℂ) {a c : ℝ}
    (ha : (2*(r:ℝ)) * Wedge.u N (spin i (complexToPlane d)) = a)
    (hc : (2*(r:ℝ)) * Wedge.radial N (spin i (complexToPlane d)) = a+c) :
    (grid r i).acts d a c := by
  intro z
  simp only [grid,Wedge.v,map_add,Wedge.radial_add,Wedge.u_add]
  constructor <;> linarith

variable [NeZero N]

theorem radius (hn : 3 ≤ N) (hr : 0 < r) (i : Fin N) :
    (grid r i).acts (ray i / (2*r)) 1 0 := by
  have he : spin i (complexToPlane (ray i / (2*r))) =
      (1/(2*r) : ℝ) • vertex N 0 := by
    have hh : ray i / (2*r) = (1/(2*r) : ℝ) • (ray i * 1) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hh,map_smul,map_smul,ray_at,OddFour.vertex_root,Fin.val_zero,pow_zero]
  apply acts
  · rw [he,Wedge.u_smul,(Wedge.vertex_zero hn).2]
    field_simp
  · rw [he,Wedge.radial_smul,(Wedge.vertex_zero hn).1,add_zero]
    field_simp

theorem median (hn : 3 ≤ N) (hr : 0 < r) (i : Fin N) :
    (grid r i).acts (ray i * (1+root N) / (4*r)) 0 1 := by
  have he : spin i (complexToPlane (ray i * (1+root N) / (4*r))) =
      (1/(4*r) : ℝ) • (vertex N 0 + vertex N 1) := by
    have hh : ray i * (1+root N) / (4*r) = (1/(4*r) : ℝ) • (ray i * (1+root N)) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hh,map_smul,map_smul,ray_at,map_add,OddFour.vertex_root,OddFour.vertex_root,
      Fin.val_zero,pow_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < N),pow_one]
  apply acts
  · rw [he,Wedge.u_smul,Wedge.u_add,(Wedge.vertex_zero hn).2,(Wedge.vertex_one hn).2]
    norm_num
  · rw [he,Wedge.radial_smul,Wedge.radial_add,(Wedge.vertex_zero hn).1,(Wedge.vertex_one hn).1]
    norm_num
    field_simp
    norm_num

theorem Setup.sector (h : Setup N n r b) (hs : Supports N n)
    (ht : Shift b (angle n) (1/(4*r))) (i : Fin N) :
    Built (shape N) b (angle n) r (ink (Tight.offset (Transport.sector i)).tri) := by
  have hn : 5 ≤ N := h.five.trans h.size
  have hr : 0 < r := lt_of_lt_of_le (by decide) h.count
  have hz := (primitive (show 0 < N by omega)).pow_eq_one
  have he : ray i ^ N = 1 := by rw [ray,← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  have ha := ht.support h.order hs he
  have hc := ha.support h.order hs hz
  have hn' : 3 ≤ N := by omega
  rw [← whole hr]
  refine h.triangle ?_ ?_ (offset_step (radius hn' hr i))
    (offset_step (median hn' hr i)) ?_
  · convert ha.add ha using 1
    ring
  · convert ha.add hc using 1
    ring
  · rw [whole hr]
    exact fun _ hz => sector_subset hn' i hz

omit [NeZero N] in
theorem Setup.half (h : Setup N n r b) (hs : Supports N n) (ht : Shift b (angle n) (1/(4*r))) :
    Built (shape N) b (angle n) r (fun z => half_sum N (z-O)) := by
  have hn : 5 ≤ N := h.five.trans h.size
  let : NeZero N := ⟨by omega⟩
  have he : (fun z => half_sum N (z-O)) = ∑ i : Fin N, ink (Tight.offset (Transport.sector i)).tri := by
    funext z
    simp only [half_sum,Finset.sum_apply,Transport.ink,Axes.tri,Tight.offset,mem_ofPred_eq]
  rw [he]
  exact Built.sum _ fun i _ => h.sector hs ht i

end Ngon.Six.Bands
