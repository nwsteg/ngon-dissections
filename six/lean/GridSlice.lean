import TriangleCut

/-!
# A triangular grid with an arbitrary number of divisions

Remove a column, then remove one square from a column. Each of
these two identities is exact on the half-open pieces.
-/
noncomputable section
namespace Ngon.Six.Bands
open Set Complex
open OddFour (Rule Form)
open Transport
open scoped Classical

def big (L : Axes) (m : ℕ) := {z | 0 ≤ L.r z ∧ 0 ≤ L.s z ∧ L.r z + L.s z < m}
def col (L : Axes) (m : ℕ) := big L (m+1) ∩ {z | L.r z < 1}

variable {L : Axes} {v w : ℂ} {k m : ℕ}

theorem under {f : ℂ → ℝ} (hf : Form f) (a : ℝ) : Rule (fun z => f z < a) :=
  (Rule.lt ((Form.const a).sub hf)).congr (fun _ => sub_pos)

theorem big_cut (L : Axes) (m : ℕ) : Cut (big L m) :=
  (Rule.le (.const _) L.hr).both ((Rule.le (.const _) L.hs).both
    (under (L.hr.add L.hs) _))

theorem col_cut (L : Axes) (m : ℕ) : Cut (col L m) := (big_cut L _).inter (under L.hr _)

theorem big_mono (L : Axes) (h : k ≤ m) : big L k ⊆ big L m := by
  rintro z ⟨hx,hy,hz⟩
  exact ⟨hx,hy,hz.trans_le (by exact_mod_cast h)⟩

theorem col_mono (L : Axes) (h : k+1 ≤ m) : col L k ⊆ big L m :=
  inter_subset_left.trans (big_mono L h)

theorem zero_big (L : Axes) : big L 0 = ∅ := by
  ext z
  simp only [big,mem_ofPred_eq,Nat.cast_zero,mem_empty_iff_false,iff_false]
  rintro ⟨hx,hy,hz⟩
  linarith

theorem zero_col (L : Axes) : col L 0 = big L 1 := by
  ext z
  simp only [col,mem_inter_iff,big,mem_ofPred_eq,Nat.zero_add,Nat.cast_one]
  exact ⟨fun h => h.1,fun h => ⟨h,by linarith [h.2.1,h.2.2]⟩⟩

theorem box_sub (L : Axes) (h : 2 ≤ m) : L.box 0 0 ⊆ big L m := by
  rintro z ⟨hx,h₁,hy,h₂⟩
  have hh : (2:ℝ) ≤ m := by exact_mod_cast h
  exact ⟨hx,hy,by linarith⟩

theorem translated {S : Set ℂ} {z : ℂ} : z ∈ (fun t => t + v) '' S ↔ z - v ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [add_sub_cancel_right]
  · exact fun h => ⟨z-v,h,sub_add_cancel ..⟩

theorem next_big (hv : L.acts v 1 0) (k : ℕ) :
    (fun z => z + v) '' big L k = big L (k+1) \ {z | L.r z < 1} := by
  ext z
  have hh := hv (z-v)
  rw [sub_add_cancel] at hh
  simp only [translated,big,mem_ofPred_eq,mem_sdiff,not_lt,Nat.cast_succ]
  obtain ⟨h₁,h₂⟩ := hh
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩
  · rintro ⟨⟨hx,hy,hz⟩,ht⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem bottom_col (L : Axes) (k : ℕ) :
    col L (k+1) ∩ {z | L.s z < 1} = L.box 0 0 := by
  ext z
  simp only [col,big,Axes.box,mem_ofPred_eq,mem_inter_iff,zero_add,Nat.cast_succ]
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  exact ⟨fun ⟨⟨⟨a,b,_⟩,c⟩,d⟩ => ⟨a,c,b,d⟩,
    fun ⟨a,c,b,d⟩ => ⟨⟨⟨a,b,by linarith⟩,c⟩,d⟩⟩

theorem next_col (hw : L.acts w 0 1) (k : ℕ) :
    (fun z => z + w) '' col L k = col L (k+1) \ {z | L.s z < 1} := by
  ext z
  have hh := hw (z-w)
  rw [sub_add_cancel] at hh
  simp only [translated,col,big,mem_ofPred_eq,mem_sdiff,mem_inter_iff,not_lt,Nat.cast_succ]
  obtain ⟨h₁,h₂⟩ := hh
  constructor
  · rintro ⟨⟨hx,hy,hz⟩,ht⟩
    exact ⟨⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  · rintro ⟨⟨⟨hx,hy,hz⟩,ht⟩,hu⟩
    exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩

theorem big_step (hv : L.acts v 1 0) (k : ℕ) : ink (big L (k+1)) =
    ink (col L k) + ink ((fun z => z+v) '' big L k) := by
  rw [next_big hv,col,split_ink]

theorem col_step (hw : L.acts w 0 1) (k : ℕ) : ink (col L (k+1)) =
    ink (L.box 0 0) + ink ((fun z => z+w) '' col L k) := by
  rw [next_col hw,← bottom_col L k,split_ink]

end Ngon.Six.Bands
