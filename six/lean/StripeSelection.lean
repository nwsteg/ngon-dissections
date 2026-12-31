import StripeTiming

/-!
# The two empty slots between colours suffice

An integer d chooses the overall offset. Each colour occupies L−2
consecutive slots in a period of rL. Both endpoints have room for
the error of less than one unit.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical

variable {n r L q : ℕ} {D v x z : ℂ} {U : Set ℂ}

def bucket (x : ℂ) (U : Set ℂ) (q : ℕ) (k : ℤ) :=
  {z ∈ U | k ≡ ⌊phase x z⌋ [ZMOD (q:ℤ)]}

def tag (n r L i : ℕ) (d : ℤ) := d+(L:ℤ)*start n r i

def select (x : ℂ) (U : Set ℂ) (r L : ℕ) (d : ℤ) (i : Fin n) :=
  ⋃ u : Fin (L-2), bucket x U (r*L) (tag n r L i.val d + u.val)

theorem selected_in (x : ℂ) (U : Set ℂ) (r L : ℕ) (d : ℤ) (i : Fin n) :
    select x U r L d i ⊆ U := by
  rintro z hz
  obtain ⟨_,h⟩ := mem_iUnion.mp hz
  exact h.1

variable {d : ℤ} {i : Fin n}

theorem selected_value (hz : z ∈ select x U r L d i) :
    ∃ a : ℤ, 0 ≤ phase x z - d - (L:ℝ)*((start n r i.val+(r:ℤ)*a:ℤ):ℝ) ∧
      phase x z - d - (L:ℝ)*((start n r i.val+(r:ℤ)*a:ℤ):ℝ) < (L:ℝ)-2 := by
  obtain ⟨u,_,hm⟩ := mem_iUnion.mp hz
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hm
  have he := congrArg (fun k : ℤ => (k:ℝ)) ha
  change (↑(⌊phase x z⌋ - (tag n r L i.val d + u.val):ℤ):ℝ) =
    ↑(((↑(r*L:ℕ):ℤ))*a:ℤ) at he
  unfold tag at he
  push_cast at he
  have hu : (u.val:ℝ)+1 ≤ (L:ℝ)-2 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show u.val+1+2 ≤ L by omega)
  obtain ⟨h₁,h₂⟩ := Int.floor_eq_iff.mp (rfl : ⌊phase x z⌋ = ⌊phase x z⌋)
  refine ⟨a,?_⟩
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u.val]

theorem Tuned.possible (h : Tuned n r L D v x) (hn : 2*r ≤ n+2) (j : Fin r)
    (hz : z ∈ select x U r L d i) :
    Possible L r (start n r (sector i j).val-j.val)
      (phase x (z + shift r D v i.val j.val)-d) := by
  obtain ⟨a,ha,hb⟩ := selected_value hz
  obtain ⟨m,hm⟩ := h.shifted i j
  obtain ⟨hl,hr⟩ := abs_lt.mp hm
  rw [← arrival hn,phase_add]
  refine ⟨a+m,?_⟩
  push_cast at ha hb ⊢
  constructor <;> linarith

theorem Tuned.distinct (h : Tuned n r L D v x) (hn : 2*r ≤ n+2) (hl : 2 < L)
    {k : Fin n} {j l : Fin r} {y : ℂ} (hz : z ∈ select x U r L d i)
    (hy : y ∈ select x U r L d k) (hh : sector i j = sector k l)
    (he : z + shift r D v i.val j.val = y + shift r D v k.val l.val) :
    i = k ∧ j = l := by
  have ha := h.possible hn j hz
  rw [hh,he] at ha
  have ht := separated hl rfl ha (h.possible hn l hy)
  subst l
  exact ⟨sector_inj hn hh,rfl⟩

end Ngon.Six.Many
