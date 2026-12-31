import InvariantViews

/-!
# The two orientation counts

On rotation-invariant functions the operator is a symmetric two by
two matrix. Its eigenvalues are the number of pieces and the imbalance
of the two orientations. When the first is nonzero modulo p,
singularity forces the second to vanish modulo p.
-/
noncomputable section
namespace Ngon.Six.Views.Balance
open RegThree Module Finset
open scoped Classical
variable {Y I G : Type*} [Fintype I] [CommGroup G]
variable {p n q e : ℕ} {K : Subfield ℂ} {R : Kernel.Rot K G} {c : ℂ} {D : Plan G I}


def count (D : Plan G I) (s : Bool) : ℕ := (univ.filter fun i => D.rev i = s).card

omit [CommGroup G] in
theorem count_add (D : Plan G I) : count D false + count D true = Fintype.card I := by
  have he := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => D.rev i = true)
  rw [add_comm,card_univ] at he
  simpa only [Bool.not_eq_true,count] using he

omit [CommGroup G] in
theorem sides (D : Plan G I) (x y : ZMod p) :
    ∑ i, (if D.rev i then y else x) = (count D false : ZMod p)*x + count D true*y := by
  rw [sum_ite]
  simp only [sum_const,nsmul_eq_mul,Bool.not_eq_true,count,add_comm]

theorem alternative (hp : p.Prime) (hk : ¬p ∣ Fintype.card I)
    {F : Bool × G → ZMod p} (hn : F ≠ 0) (hf : reduced (moves R c D) p F = 0)
    (hc : ∀ s z, F (s,z) = F (s,1)) :
    (count D false : ZMod p) = (count D true : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let x := F (false,1)
  let y := F (true,1)
  have h₀ : count D false*x + count D true*y = 0 := by
    rw [← sides]
    have he := congrFun hf (false,1)
    change ∑ i, F ((moves R c D).step i (false,1)) = 0 at he
    rw [← he]
    refine sum_congr rfl ?_
    intro i _
    cases hr : D.rev i <;> simp only [moves,nextView,Equiv.coe_fn_mk,hr,Bool.false_xor,
      Bool.false_eq_true,ite_true,ite_false]
    · exact (hc _ _).symm
    exact (hc _ _).symm
  have h₁ : count D false*y + count D true*x = 0 := by
    rw [← sides]
    have he := congrFun hf (true,1)
    change ∑ i, F ((moves R c D).step i (true,1)) = 0 at he
    rw [← he]
    refine sum_congr rfl ?_
    intro i _
    cases hr : D.rev i <;> simp [moves,nextView,hr,x,y,hc]
  have h₂ : (Fintype.card I : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hk
  have he : y = -x := by
    apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp (show (Fintype.card I : ZMod p)*(y+x) = 0 from ?_)).resolve_left h₂
    rw [← count_add D,Nat.cast_add]
    linear_combination h₀ + h₁
  have hx : x ≠ 0 := by
    intro hz
    apply hn
    funext ⟨s,z⟩
    rw [hc]
    cases s
    · exact hz
    exact he.trans (by rw [hz,neg_zero]; rfl)
  rw [he,mul_neg,← sub_eq_add_neg,← sub_mul] at h₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right hx)

theorem equal [Fintype G] (hp : p.Prime)
    {a : G} (ha : a^(p^e) = 1) (hgen : ∀ z, ∃ l : ℕ, a^l = z)
    (hk : 0 < Fintype.card I) (hlt : Fintype.card I < p)
    (hd : LinearMap.det (op (moves R c D)) = 0) :
    count D false = count D true := by
  obtain ⟨F,hf,hm,hc⟩ := invariant hp ha hgen hd
  have he := congrArg ZMod.val (alternative hp (Nat.not_dvd_of_pos_of_lt hk hlt) hf hm hc)
  have ht := count_add D
  rwa [ZMod.val_natCast_of_lt (by omega : count D false < p),
    ZMod.val_natCast_of_lt (by omega : count D true < p)] at he

end Ngon.Six.Views.Balance
