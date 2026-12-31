import LegalTriangle
import ScaleChoice
import RegularDissection.WedgeDepth

/-!
# A signed filling of each basic triangle

The coordinates and vertex values come from RegularDissection.Blocks.Wedge.
We use a separate triangle for each rotation, with the same two
physical centres throughout.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set Pentagon RegularDissection
open RegularDissection.Blocks
open OddFour (vertex root body polygon Rule Form Flat)

variable {n q : ℕ} {b : ℝ}

theorem spun_form {f : Plane → ℝ} (hf : Coordinate f) (i : Fin n) :
    Form (fun z => 3 * f (spin i (complexToPlane z))) := by
  simp only [spin_complex]
  exact Form.scale 3 (Form.comp (f := fun z => f (complexToPlane z))
    (u := fun z => root n ^ i.val * z) hf (Flat.id.mul _))

def sector (i : Fin n) : Axes where
  r z := 3 * Wedge.u n (spin i (complexToPlane z))
  s z := 3 * Wedge.v n (spin i (complexToPlane z))
  hr := spun_form (Wedge.u_affine _) _
  hs := spun_form (Wedge.v_affine _) _

theorem sector_iff (i : Fin n) (z : ℂ) :
    z ∈ (sector i).tri ↔
      0 ≤ Wedge.u n (spin i (complexToPlane z)) ∧
      0 ≤ Wedge.v n (spin i (complexToPlane z)) ∧
      Wedge.radial n (spin i (complexToPlane z)) < 1 := by
  simp only [Axes.tri,sector,mem_ofPred_eq,← mul_add,Wedge.uv]
  constructor <;> rintro ⟨hx,hy,hz⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem sector_subset (hn : 3 ≤ n) (i : Fin n) :
    (sector i).tri ⊆ body n := by
  let : NeZero n := ⟨by omega⟩
  intro z hz
  obtain ⟨hx,hy,hs⟩ := (sector_iff i z).mp hz
  have ht := Wedge.K_subset hn zero_lt_one ((Wedge.mem _).mpr ⟨hx,hy,hs.le⟩)
  change (1 : ℝ)⁻¹ • spin i (complexToPlane z) ∈ polygon n at ht
  rw [inv_one,one_smul] at ht
  have hm := spin_mem (-i) ht
  rwa [spin_neg_spin] at hm

theorem sector_action (i : Fin n) (d : ℂ) {a c : ℝ}
    (ha : 3 * Wedge.u n (spin i (complexToPlane d)) = a)
    (hc : 3 * Wedge.radial n (spin i (complexToPlane d)) = a+c) :
    (sector i).acts d a c := by
  intro z
  simp only [sector,Wedge.v,map_add,Wedge.radial_add,Wedge.u_add]
  constructor <;> linarith

variable [NeZero n]

def ray (i : Fin n) := root n ^ (-i).val

theorem ray_at (i : Fin n) (z : ℂ) :
    spin i (complexToPlane (ray i * z)) = complexToPlane z := by
  rw [ray,← spin_complex,spin_spin_neg]

theorem radial_step (hn : 3 ≤ n) (i : Fin n) :
    (sector i).acts (ray i / 3) 1 0 := by
  have he : spin i (complexToPlane (ray i / 3)) = (1/3 : ℝ) • vertex n 0 := by
    have hh : ray i / 3 = (1/3 : ℝ) • (ray i * 1) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hh,map_smul,map_smul,ray_at,OddFour.vertex_root,Fin.val_zero,pow_zero]
  apply sector_action
  · rw [he,Wedge.u_smul,(Wedge.vertex_zero hn).2]; norm_num
  · rw [he,Wedge.radial_smul,(Wedge.vertex_zero hn).1]; norm_num

theorem median_step (hn : 3 ≤ n) (i : Fin n) :
    (sector i).acts (ray i * (1+root n) / 6) 0 1 := by
  have he : spin i (complexToPlane (ray i * (1+root n) / 6)) =
      (1/6 : ℝ) • (vertex n 0 + vertex n 1) := by
    have hh : ray i * (1+root n) / 6 = (1/6 : ℝ) • (ray i * (1+root n)) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hh,map_smul,map_smul,ray_at,map_add,OddFour.vertex_root,OddFour.vertex_root,
      Fin.val_zero,pow_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),pow_one]
  apply sector_action
  · rw [he,Wedge.u_smul,Wedge.u_add,(Wedge.vertex_zero hn).2,(Wedge.vertex_one hn).2]
    norm_num
  · rw [he,Wedge.radial_smul,Wedge.radial_add,(Wedge.vertex_zero hn).1,(Wedge.vertex_one hn).1]
    norm_num

theorem legal_sector (hn : 7 ≤ n) (hb : Allowed b) (hq : Order q)
    (h : Small (angle q)) (hs : Supports n q) (ht : Shift b (angle q) (1/6)) (i : Fin n) :
    Legal (body n) b (angle q) (ink (sector i).tri) := by
  have hz := (primitive (show 0 < n by omega)).pow_eq_one
  have he : ray i ^ n = 1 := by rw [ray,← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  have ha := ht.support hq hs he
  have hc := ha.support hq hs hz
  have hn' : 3 ≤ n := by omega
  refine legal_triangle (regular hn) hb hq h ?_ ?_ (radial_step hn' i)
    (median_step hn' i) (sector_subset hn' i)
  · convert ha.add ha using 1
    ring
  · convert ha.add hc using 1
    ring

end Ngon.Six.Transport
