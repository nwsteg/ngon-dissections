import Wheel

/-!
# Rearranging all placement and packet indices

The reflected packets run through their H positions in reverse.
A collision therefore gives two entries of the cyclic schedule.
-/
noncomputable section
namespace Ngon.Six.Many
open Set Complex
open scoped ComplexConjugate Classical
open Metric MeasureTheory
open RegThree (Iso Region)
open scoped Pointwise ENNReal
open OddFour (body root Rule Form)
open Transport (angle arc Cut)
open Seven (area cut_meas cut_iUnion iso_area iso_measurable)
open Views (mirror revolve)
open Transport (circle primitive)

variable {n r L : ℕ} {a x : ℂ}

abbrev Index (m : ℕ) := Bool × Fin m

def place (n r : ℕ) (a : ℂ) (p : Index r) :=
  (wheel n a p.2.val).trans (mirror p.1)

def tile (p : Index n) := place n n 0 p

def packet (r : ℕ) (a : ℂ) (i : Fin n) : Iso :=
  if cross r i.val then ((wheel n a i.val).trans (wheel n (conj a) (r-1))).trans (mirror true)
  else wheel n a i.val

def slot (i : Fin n) (p : Index r) : Index r :=
  if cross r i.val then (!p.1,p.2.rev) else p

def sheet (i : Fin n) (p : Index r) : Index n :=
  ((slot i p).1, sector i (slot i p).2)

theorem slot_inj (i : Fin n) : Function.Injective (slot (r := r) i) := by
  rintro ⟨s,j⟩ ⟨b,k⟩ he
  by_cases hi : cross r i.val
  · simpa [slot,hi] using he
  simpa [slot,hi] using he

theorem reverse_step (hn : 0 < n) (a x : ℂ) (j : Fin r) :
    wheel n a j.val (conj (wheel n (conj a) (r-1) x)) =
      conj (wheel n (conj a) j.rev.val x) := by
  have he : r-1 = j.rev.val+j.val := by rw [Fin.val_rev]; omega
  rw [he,wheel_add,wheel_cancel hn]

theorem normalized (a : ℂ) (i : Fin n) (p : Index r) (x : ℂ) :
    place n r a p (packet r a i x) = mirror (slot i p).1
      (wheel n a (sheet i p).2.val (x + shift r (root n) (gap n a) i.val (slot i p).2.val)) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨s,j⟩ := p
  by_cases hi : cross r i.val
  · simp only [place,packet,sheet,slot,shift,hi,ite_true,IsometryEquiv.trans_apply,
      wheel_sector,← wheel_travel hn]
    change mirror s (wheel n a j.val (conj (wheel n (conj a) (r-1) (wheel n a i.val x)))) = _
    rw [reverse_step hn]
    cases s
    · rfl
    · exact starRingEnd_self_apply _
  simp only [place,packet,sheet,slot,shift,hi,ite_false,IsometryEquiv.trans_apply,
    add_zero,wheel_sector,wheel_add]

theorem nearby (a : ℂ) (i : Fin n) (p : Index r) (x : ℂ) :
    dist (place n r a p (packet r a i x)) (tile (sheet i p) x) ≤ 4*‖a‖ := by
  have hn := Nat.zero_lt_of_lt i.isLt
  rw [normalized]
  change dist _ (mirror (slot i p).1 (wheel n 0 (sheet i p).2.val x)) ≤ _
  rw [IsometryEquiv.dist_eq]
  unfold sheet
  simp only [wheel_sector]
  by_cases hi : cross r i.val
  · rw [shift,ite_eq_left hi,← wheel_travel hn,wheel_add]
    let k := (slot i p).2.val
    refine (dist_triangle _ (wheel n (conj a) k (wheel n 0 i.val x)) _).trans ?_
    rw [IsometryEquiv.dist_eq]
    have hw := wheel_move hn (conj a) k (wheel n 0 i.val x)
    rw [norm_conj] at hw
    exact (add_le_add (wheel_move hn a i.val x) hw).trans_eq (by ring)
  rw [shift,ite_eq_right hi,add_zero]
  exact (wheel_move hn _ _ _).trans (by linarith [norm_nonneg a])

end Ngon.Six.Many
