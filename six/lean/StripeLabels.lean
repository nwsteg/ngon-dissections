import FreePowers

/-!
# The cyclic schedule for 2r copies in n sectors

Start one packet in each sector. The first r−1 packets use H and
the rest use T. Arrange one phase jump at the instant when the
last of those H packets first advances. Every sector then sees
each of the r stripe colours just once.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical

variable {n r L : ℕ}

abbrev cross (r i : ℕ) : Prop := i+1 < r

def start (n r i : ℕ) : ℤ := (i:ℤ) + if cross r i then n else 0

def jump (n r i j : ℕ) : ℤ :=
  if cross r i ∧ ¬cross r (i+j) then -(n:ℤ) else 0

def sector (i : Fin n) (j : Fin r) : Fin n :=
  ⟨(i.val+j.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem sector_value (hn : 2*r ≤ n+2) (i : Fin n) (j : Fin r) :
    (sector i j).val = if i.val+j.val < n then i.val+j.val else i.val+j.val-n := by
  change (i.val+j.val)%n = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem sector_inj (hn : 2*r ≤ n+2) {i k : Fin n} {j : Fin r} (he : sector i j = sector k j) :
    i = k := by
  have h := congrArg Fin.val he
  rw [sector_value hn,sector_value hn] at h
  split_ifs at h <;> omega

theorem arrival (hn : 2*r ≤ n+2) (i : Fin n) (j : Fin r) :
    start n r i.val + jump n r i.val j.val =
    start n r (sector i j).val - j.val := by
  simp only [start,jump,cross,sector_value hn]
  grind

def target (n r L i : ℕ) : ℝ :=
  if i+2 = r then -((L:ℝ)*n) else 0

theorem jump_zero (n r i : ℕ) : jump n r i 0 = 0 := by simp [jump]

theorem update (n L : ℕ) {r i : ℕ} (hi : cross r i) (j : ℕ) :
    (L:ℝ)*jump n r i (j+1) = L*jump n r i j + target n r L (i+j) := by
  simp only [jump,hi,true_and,target]
  unfold cross
  split_ifs <;> try omega
  all_goals push_cast; ring

theorem no_jump (n : ℕ) {r i : ℕ} (hi : ¬cross r i) (j : ℕ) :
    jump n r i j = 0 := by simp [jump,hi]

theorem slot_unique {j k : Fin r} {a b : ℤ} {u : ℤ}
    (he : u-j.val + (r:ℤ)*a = u-k.val + (r:ℤ)*b) : j = k := by
  have h : (j.val:ℤ) ≡ k.val [ZMOD (r:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨b-a,by linarith⟩
  rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

def Possible (L r : ℕ) (s : ℤ) (t : ℝ) :=
  ∃ a : ℤ, -1 < t-(L:ℝ)*((s + (r:ℤ)*a:ℤ):ℝ) ∧ t-(L:ℝ)*((s + (r:ℤ)*a:ℤ):ℝ) < (L:ℝ)-1

theorem separated {s s' : ℤ} {t : ℝ} {j k : Fin r} (hl : 2 < L)
    (hs : s = s') (h : Possible L r (s-j.val) t) (h' : Possible L r (s'-k.val) t) : j = k := by
  subst s'
  obtain ⟨a,h₁,h₂⟩ := h
  obtain ⟨b,h₃,h₄⟩ := h'
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  apply slot_unique (u := s) (a := a) (b := b)
  have hh (p q : ℤ) (h₅ : -1 < t-(L:ℝ)*p) (h₆ : t-(L:ℝ)*q < (L:ℝ)-1) : p ≤ q := by
    by_contra! h₇
    have hi : (q:ℝ)+1 ≤ p := by exact_mod_cast h₇
    linarith [mul_le_mul_of_nonneg_left hi hp.le]
  exact le_antisymm (hh _ _ h₁ h₄) (hh _ _ h₃ h₂)

end Ngon.Six.Many
