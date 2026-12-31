import ModViews
import RootDeck

/-!
# A null vector constant on each of the two rotation orbits

Apply the rotation difference repeatedly inside the nullspace.
Its last nonzero value is fixed. The deck is cyclic, so that value
has at most two different entries.
-/
noncomputable section
namespace Ngon.Six.Views.Balance
open RegThree Module Finset
open scoped Classical
variable {Y I G : Type*} [Fintype I] [CommGroup G]
variable {p n q e : ℕ} {K : Subfield ℂ} {R : Kernel.Rot K G} {c : ℂ} {D : Plan G I}

theorem fixed (a : G) (m : ℕ) {F : Bool × G → ZMod p} (hF : F ≠ 0)
    (h : reduced (moves R c D) p F = 0)
    (he : ((rotate p a - 1)^m) F = 0) :
    ∃ H, H ≠ 0 ∧ reduced (moves R c D) p H = 0 ∧ rotate p a H = H := by
  induction m generalizing F with
  | zero => exact (hF (by simpa using he)).elim
  | succ m ih =>
    by_cases hz : (rotate p a - 1) F = 0
    · rw [LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero] at hz
      exact ⟨F,hF,h,hz⟩
    rw [pow_succ,mul_apply_eq_comp] at he
    exact ih hz (difference a h) he

theorem generator (hq : 0 < q) : ∃ a : Spin q, a^q = 1 ∧ ∀ z : Spin q, ∃ l : ℕ, a^l = z := by
  let : NeZero q := ⟨hq.ne'⟩
  have hr := root_primitive hq
  obtain ⟨a,ha⟩ := spin_onto (hr.ne_zero hq.ne') hr.pow_eq_one
  refine ⟨a,(rotations hq).inj ?_,?_⟩
  · change spin q (a^q) = spin q 1
    rw [map_pow,spin_pow,map_one]
  intro z
  obtain ⟨l,_,hl⟩ := hr.eq_pow_of_pow_eq_one (spin_pow z)
  refine ⟨l,(rotations hq).inj ?_⟩
  change spin q (a^l) = spin q z
  rw [map_pow,ha,hl]

theorem constant {H : Bool × G → ZMod p} {a : G}
    (ha : ∀ z, ∃ l : ℕ, a^l = z) (h : rotate p a H = H) (s : Bool) (z : G) :
    H (s,z) = H (s,1) := by
  obtain ⟨l,rfl⟩ := ha z
  have he : (rotate p a ^ l) H = H := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ',mul_apply_eq_comp,ih,h]
  simpa only [rotate_power,mul_one] using congrFun he (s,1)

theorem invariant [Fintype G] (hp : p.Prime)
    {a : G} (ha : a^(p^e) = 1) (hgen : ∀ z, ∃ l : ℕ, a^l = z)
    (hd : LinearMap.det (op (moves R c D)) = 0) :
    ∃ F, F ≠ 0 ∧ reduced (moves R c D) p F = 0 ∧ ∀ s z, F (s,z) = F (s,1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,hF,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp (reduce_det _ p hd))
  obtain ⟨H,h₁,h₂,h₃⟩ := fixed a (p^e) hn (LinearMap.mem_ker.mp hF) (by
    rw [nilpotent hp ha,LinearMap.zero_apply])
  exact ⟨H,h₁,h₂,constant hgen h₃⟩

end Ngon.Six.Views.Balance
