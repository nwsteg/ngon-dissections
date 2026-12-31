import DihedralViews
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-!
# The view matrix after forgetting translations

Reduce the endpoint operator by setting every monomial to one and
then reducing its coefficient modulo p. Singularity persists. For
a deck of rotations of p-power order, the difference between rotation
and identity is nilpotent in characteristic p.
-/
noncomputable section
namespace Ngon.Six.Views.Balance
open RegThree Module Finset
open scoped Classical
variable {Y I G : Type*} [Fintype I] [CommGroup G]
variable {p n q e : ℕ} {K : Subfield ℂ} {R : Kernel.Rot K G} {c : ℂ} {D : Plan G I}

def reduced (M : Moves Y I) (p : ℕ) : End (ZMod p) (Y → ZMod p) where
  toFun F y := ∑ i, F (M.step i y)
  map_add' F H := by funext y; simp only [Pi.add_apply,sum_add_distrib]
  map_smul' t F := by funext y; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

theorem reduce_det [Fintype Y] (M : Moves Y I) (p : ℕ) (h : LinearMap.det (op M) = 0) :
    LinearMap.det (reduced M p) = 0 := by
  let a : Mass →+* ZMod p := (Int.castRingHom (ZMod p)).comp weight
  have hx (x : ℂ) : a (X x) = 1 := by simp [a]
  have he : a.mapMatrix (LinearMap.toMatrix' (op M)) = LinearMap.toMatrix' (reduced M p) := by
    ext y z
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix'_apply,
      LinearMap.toMatrix'_apply,apply_op,map_sum]
    change _ = ∑ i, (Pi.single z 1 : Y → ZMod p) (M.step i y)
    refine sum_congr rfl ?_
    intro i _
    simp only [map_mul,hx,one_mul,Pi.single_apply]
    split <;> simp
  rw [← LinearMap.det_toMatrix',← he,← RingHom.map_det,LinearMap.det_toMatrix',h,map_zero]

def rotate (p : ℕ) (a : G) : End (ZMod p) (Bool × G → ZMod p) where
  toFun F y := F (turnView a y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotate_power (p : ℕ) (a : G) (l : ℕ) (F : Bool × G → ZMod p) (s : Bool) (z : G) :
    (rotate p a ^ l) F (s,z) = F (s,a^l * z) := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (rotate p a ^ l) F (s,a*z) = _
    rw [ih,pow_succ,mul_assoc]

theorem nilpotent (hp : p.Prime) {a : G} (ha : a^(p^e) = 1) :
    (rotate p a - 1) ^ (p^e) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (End (ZMod p) (Bool × G → ZMod p)) p :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod p) (End (ZMod p) (Bool × G → ZMod p))).injective p
  rw [sub_pow_char_pow_of_commute p e (Commute.one_right _),one_pow,sub_eq_zero]
  ext F ⟨s,z⟩
  rw [rotate_power,ha,one_mul]
  rfl

theorem difference (a : G) {F : Bool × G → ZMod p}
    (h : reduced (moves R c D) p F = 0) :
    reduced (moves R c D) p ((rotate p a - 1) F) = 0 := by
  rw [LinearMap.sub_apply,one_apply_eq_self,map_sub,h,sub_zero]
  funext y
  have he := congrFun h (turnView a y)
  change ∑ i, F (turnView a ((moves R c D).step i y)) = 0
  simp only [reduced,LinearMap.coe_mk,AddHom.coe_mk,step_turn,Pi.zero_apply] at he
  exact he

end Ngon.Six.Views.Balance
