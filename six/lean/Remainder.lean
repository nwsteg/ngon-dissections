import ForceRank

/-!
# Endpoint equations modulo the translations

Test a single nonzero class of endpoints. The rotation index can be
summed away, so the left side is divisible by the number of copies.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Finset Kernel
open scoped ComplexConjugate Classical

variable {Y I G : Type*} [Fintype Y] [Fintype I] {M : Moves Y I}

theorem read_op (F : Y → Mass) (f : ℂ → ℤ)
    (hf : ∀ i y t, f (t + M.shift i y) = f t) :
    (Fintype.card I : ℤ) ∣ ∑ y, readAt f (op M F y) := by
  refine ⟨∑ y, readAt f (F y), ?_⟩
  have hm (i : I) (y : Y) : (fun t => f (t + M.shift i y)) = f := funext (hf i y)
  simp only [apply_op, map_sum, read_shift, hm]
  rw [sum_comm]
  have e (i : I) : ∑ y, readAt f (F (M.step i y)) = ∑ y, readAt f (F y) :=
    Equiv.sum_comp (M.step i) (fun y => readAt f (F y))
  simp only [e, sum_const, card_univ, nsmul_eq_mul]

theorem read_bit (f : ℂ → ℤ) {m : Mass} (hm : m = 0 ∨ m = 1) (u : Mass) :
    readAt f (u * m) = weight m * readAt f u := by
  rcases hm with rfl|rfl <;> simp

theorem divides {A B : Y → Mass} {r : ℂ} (he : Solves M r A B)
    (ha : ∀ y, A y = 0 ∨ A y = 1) (hb : ∀ y, B y = 0 ∨ B y = 1)
    (f : ℂ → ℤ) (hf : ∀ i y t, f (t + M.shift i y) = f t)
    (j : ℕ) (hj : f (-(r^(j+1))) = f (-(r^j))) :
    (Fintype.card I : ℤ) ∣ (∑ y, weight (A y)) * (f (r^(j+1)) - f (r^j)) := by
  obtain ⟨F,hF⟩ := he
  have h := read_op (F j) f hf
  rw [hF] at h
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, read_bit f (ha _),
    read_bit f (hb _), edge, opp, map_sub, read_X, hj, sub_self, mul_zero, add_zero,
    sum_mul] using h

variable {L : Type*} [AddCommGroup L]

theorem adjacent {A B : Y → Mass} {r : ℂ} (he : Solves M r A B)
    (ha : ∀ y, A y = 0 ∨ A y = 1) (hb : ∀ y, B y = 0 ∨ B y = 1)
    (hk : ¬ (Fintype.card I : ℤ) ∣ ∑ y, weight (A y))
    (p : ℂ →+ L) (hp : ∀ i y, p (M.shift i y) = 0)
    (hneg : ∀ z : L, z ≠ 0 → -z ≠ z) (j : ℕ) :
    p (r^(j+1)) = p (r^j) ∨ p (r^(j+1)) = -p (r^j) := by
  let a := p (r^(j+1))
  let b := p (r^j)
  let χ := fun x z : L => if z = x then (1 : ℤ) else 0
  have hd (x : L) (h : -a ≠ x) (g : -b ≠ x) :
      (Fintype.card I : ℤ) ∣ (∑ y, weight (A y)) * (χ x a - χ x b) := by
    apply divides he ha hb (fun z => χ x (p z)) _ j
    · simp only [map_neg]
      change χ x (-a) = χ x (-b)
      simp [χ, h, g]
    · intro i y z
      rw [map_add, hp, add_zero]
  change a = b ∨ a = -b
  by_contra! h
  apply hk
  by_cases hn : a = 0
  · have hnb : b ≠ 0 := fun heq => h.1 (hn.trans heq.symm)
    have hna : -a ≠ b := by simpa [hn, eq_comm] using hnb
    simpa [χ, h.1] using hd b hna (hneg _ hnb)
  · have hnb : -b ≠ a := Ne.symm h.2
    simpa [χ, Ne.symm h.1] using hd a (hneg _ hn) hnb

theorem all_signs {r : ℂ} {p : ℂ →+ L}
    (h : ∀ j : ℕ, p (r^(j+1)) = p (r^j) ∨ p (r^(j+1)) = -p (r^j))
    (j : ℕ) : p (r^j) = p 1 ∨ p (r^j) = -p 1 := by
  induction j with
  | zero => exact .inl (by rw [pow_zero])
  | succ j ih =>
    rcases h j with he|he <;> rcases ih with hi|hi <;> simp [he, hi]

variable {K : Subfield ℂ} [CommGroup G] {R : Rot K G} {c : ℂ} {D : Plan G I} {d : ℂ}

def project (V : Submodule K ℂ) (d : ℂ) : ℂ →+ (ℂ ⧸ V) :=
  V.mkQ.toAddMonoidHom.comp (AddMonoidHom.mulLeft d)

omit [Fintype I] in
theorem killed (hc : ‖c‖ = 1) (hd : d * c = conj d) (i : I) (y : Bool × G) :
    project (translations K (offsets D d)) d ((moves R c D).shift i y) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change d * (R.val y.2 * firstFlip c y.1 (firstFlip c (D.rev i) (D.b i))) ∈ _
  rw [mul_left_comm]
  apply mem_turn
  have hx : d * D.b i ∈ translations K (offsets D d) :=
    member K (offsets D d) (.inl i)
  have hy : d * (c * conj (D.b i)) ∈ translations K (offsets D d) := by
    rw [← mul_assoc, hd, ← map_mul]
    exact member K (offsets D d) (.inr i)
  obtain ⟨o,z⟩ := y
  change d * firstFlip c o (firstFlip c (D.rev i) (D.b i)) ∈ _
  by_cases h : o = D.rev i
  · rw [h, flip_twice c hc]
    exact hx
  · have hn : o = !(D.rev i) := by revert h; cases o <;> cases D.rev i <;> simp
    rw [hn, other_flip]
    exact hy

theorem minus_ne (K : Subfield ℂ) [Module K L] (z : L) (hz : z ≠ 0) : -z ≠ z := by
  intro h
  have e : (-1 : K) • z = (1 : K) • z := by simp [h]
  have : (-1 : K) = 1 := smul_left_injective K hz e
  norm_num at this

variable [Fintype G]

theorem signs_mod {B : Bool × G → Mass} {r : ℂ}
    (he : Solves (moves R c D) r (target true) B)
    (hb : ∀ y, B y = 0 ∨ B y = 1) (hk : 3 ≤ Fintype.card I)
    (hc : ‖c‖ = 1) (hd : d * c = conj d) (j : ℕ) :
    let p := project (translations K (offsets D d)) d
    p (r^j) = p 1 ∨ p (r^j) = -p 1 :=
  all_signs (adjacent he (target_bit true) hb (target_small true _ hk) _
    (killed hc hd) (minus_ne K)) j

end Ngon.Six.Views
