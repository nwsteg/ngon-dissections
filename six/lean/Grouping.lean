import FortyTwo

/-!
# Turning the 42 positions into six rigid groups

Take the three columns at row 1, the three at row 4, and a reflected
copy at row 0. The last copy runs backwards across row 0.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate
open MeasureTheory RegThree
open scoped Pointwise ENNReal

open Transport.Tight (O)
open Views (Slots)

abbrev Packet := Option (Bool × Fin 3)

def row (h : Bool) : ℕ := if h then 4 else 1

def readback (k : Fin 3) : Fin 3 := ⟨2-k.val,by omega⟩

def route (i : Slots) : Packet → Address
  | none => ((!i.1,0),readback i.2)
  | some (h,j) => ((i.1,roll (row h + i.2.val)),j)

theorem packet_card : Fintype.card Packet = 7 := by simp [Packet]

theorem route_unique : ∀ (i k : Slots) (p q : Packet),
    route i p = route k q → i = k ∧ p = q := by
  rintro ⟨s,l⟩ ⟨s',l'⟩ p q
  rcases p with _|⟨h,j⟩ <;> rcases q with _|⟨h',j'⟩
  · simp [route,readback,Fin.ext_iff]
    grind
  · cases h' <;> simp [route,row,roll,Fin.ext_iff] <;> omega
  · cases h <;> simp [route,row,roll,Fin.ext_iff] <;> omega
  · cases h <;> cases h' <;> simp [route,row,roll,Fin.ext_iff] <;> grind

def part (d : ℝ) (p : Packet) : Iso :=
  (match p with
   | none => ((advance (-d) 2).trans (Views.mirror true))
   | some (h,j) => (advance (-d) j.val).trans (advance d (row h))).trans
    (IsometryEquiv.addRight O)

theorem slot_at (b : ℝ) (s : Bool) (k : Fin 3) (x : ℂ) :
    moves b (s,k) (x+O) = Views.mirror s (advance (delta b) k.val x) := by
  have he : moves b (false,k) (x+O) = advance (delta b) k.val x := by
    obtain ⟨h₀,h₁,h₂⟩ := first_three b x
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂
  cases s
  · exact he
  · change _ = conj (advance (delta b) k.val x)
    rw [← he]
    simp [moves,Transport.Tight.place_apply,Views.motion_at,Transport.Tight.conj_O]

theorem cancel_H (d : ℝ) (x : ℂ) :
    turn d (conj (turn (-d) x)) = conj x := by
  rw [mirror_turn,IsometryEquiv.apply_symm_apply]

theorem backward (d : ℝ) (k : Fin 3) (x : ℂ) :
    advance d k.val (conj (advance (-d) 2 x)) =
    conj (advance (-d) (readback k).val x) := by
  fin_cases k
  · rfl
  · exact cancel_H d (turn (-d) x)
  · change turn d (turn d (conj (turn (-d) (turn (-d) x)))) = _
    rw [cancel_H,cancel_H]
    rfl

theorem part_at (b : ℝ) (i : Slots) (p : Packet) (x : ℂ) :
    moves b i (part (delta b) p x) = cell (delta b) (route i p) x := by
  obtain ⟨s,k⟩ := i
  rcases p with _|⟨h,j⟩
  · change moves b (s,k) (conj (advance (-(delta b)) 2 x)+O) =
      Views.mirror (!s) (advance (-(delta b)) (readback k).val x)
    rw [slot_at,backward]
    cases s
    · rfl
    · exact starRingEnd_self_apply _
  · change moves b (s,k) (advance (delta b) (row h) (advance (-delta b) j.val x)+O) =
      Views.mirror s (advance (delta b) (roll (row h+k.val)).val (advance (-delta b) j.val x))
    rw [slot_at,cycle,advance_add]

end Ngon.Six.Seven
