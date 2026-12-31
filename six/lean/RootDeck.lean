import CoprimeFields
import DihedralViews
import RegThree.Exterior

/-!
# The finite family of directions

There are q rotations and q reversed views. Pick the reference
reflection, when possible, to be a symmetry of the polygon.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Kernel IntermediateField
open scoped IntermediateField ComplexConjugate Classical

abbrev Spin (q : ℕ) := rootsOfUnity q ℂ

def spin (q : ℕ) : Spin q →* ℂ where
  toFun z := z.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

variable {n q : ℕ}

theorem spin_pow (z : Spin q) : spin q z ^ q = 1 :=
  (mem_rootsOfUnity' q z.val).mp z.property

theorem spin_onto {z : ℂ} (hz : z ≠ 0) (he : z ^ q = 1) : ∃ a : Spin q, spin q a = z :=
  ⟨⟨Units.mk0 z hz,(mem_rootsOfUnity' _ _).mpr he⟩,rfl⟩

def base (q : ℕ) : Subfield ℂ := (ℚ⟮root q⟯ : IntermediateField ℚ ℂ).toSubfield

theorem small_base (hq : 0 < q) : Countable (base q) :=
  Fields.small hq (root_primitive hq)

def rotations (hq : 0 < q) : Rot (base q) (Spin q) where
  val := spin q
  inj := fun _ _ he => Subtype.ext (Units.ext he)
  norm := fun z => Complex.norm_eq_one_of_pow_eq_one (spin_pow z) hq.ne'
  mem z := by
    let : NeZero q := ⟨hq.ne'⟩
    obtain ⟨j,_,he⟩ := (root_primitive hq).eq_pow_of_pow_eq_one (spin_pow z)
    rw [← he]
    exact pow_mem (mem_adjoin_simple_self ℚ (root q)) _
  closed := fun _ hz => Fields.stable hq (root_primitive hq) hz

theorem base_indep (hn : 0 < n) (hq : 0 < q) (hg : Nat.Coprime q n) :
    LinearIndependent (base q) (fun i : Fin (Nat.totient n) => root n ^ i.val) :=
  Fields.indep hn hq (root_primitive hn) (root_primitive hq) hg

theorem only_one (hg : Nat.Coprime q n) (z : Spin q) : spin q z ^ n = 1 ↔ z = 1 := by
  constructor
  · intro hz
    have he := pow_gcd_eq_one.mpr ⟨spin_pow z, hz⟩
    rw [hg.gcd_eq_one, pow_one] at he
    exact Subtype.ext (Units.ext he)
  · rintro rfl
    simp

variable {G : Type*} [CommGroup G] {K : Subfield ℂ}

def facing (R : Rot K G) (c : ℂ) (y : Bool × G) :=
  if y.1 then R.val y.2 * c else R.val y.2

def aligned (q n : ℕ) (c : ℂ) := c ^ n = 1 ∨ ∀ a : Spin q, (spin q a * c)^n ≠ 1

theorem align (q n : ℕ) (w : ℂ) : ∃ a : Spin q, aligned q n (spin q a * w) := by
  by_cases h : ∃ a : Spin q, (spin q a * w)^n = 1
  · obtain ⟨a,ha⟩ := h
    exact ⟨a, .inl ha⟩
  · exact ⟨1, .inr (by intro b; simpa using fun hb => h ⟨b,hb⟩)⟩

theorem hits {c : ℂ} (hq : 0 < q) (hg : Nat.Coprime q n) (ha : aligned q n c)
    (y : Bool × Spin q) :
    hit n (facing (rotations hq) c y) 0 = target (decide (c^n = 1)) y := by
  obtain ⟨_|_,z⟩ := y
  · simp [hit, facing, rotations, only_one hg, target]
  · rcases ha with ha|ha
    · simp [hit, facing, rotations, mul_pow, ha, only_one hg, target]
    · have hn : c^n ≠ 1 := by simpa using ha 1
      simp [hit, facing, rotations, hn, ha, target]

theorem hit_bit (n : ℕ) (t : ℂ) : hit n t 0 = 0 ∨ hit n t 0 = 1 := by
  unfold hit
  split <;> simp

end Ngon.Six.Views
