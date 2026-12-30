import Std

/-!
The six-digit block argument in triples.md. No polynomial computations or
geometric facts are assumed in this lemma. Carries record the integer part
gained by one step in the fractional rotation.
-/

namespace Ngon.Triples

/-- A notch start shifted through c carries stays two columns away from q. -/
def apart (p q c : Nat) : Bool := decide (p + c + 2 ≤ q ∨ q + 2 ≤ p + c)

/-- At each digit, check both the one-step and two-step distances.
The last two digits are supplied by the next block. -/
def spaced : List Nat → List Nat → Bool
  | p :: q :: r :: rest, c :: d :: more =>
    apart p q c && apart p r (c+d) && spaced (q :: r :: rest) (d :: more)
  | [_,_], [_] => true
  | _, _ => false

/-- One zero and one unit per low-high pair, then one last unit. -/
def carries : Nat → List Nat
  | 0 => [1]
  | h+1 => 0 :: 1 :: carries h

def block : List Nat := [0,2,5,0,3,5]

/-- The six-digit prefix and the three endings used in the generator. -/
def word : Nat → List Nat
  | 0 => []
  | 1 => [0,2,5]
  | 2 => [0,2,5,0,3]
  | 3 => [0,2,5,1,0,4,3]
  | h+4 => block ++ word (h+1)

structure Valid (xs : List Nat) (h : Nat) : Prop where
  size : xs.length = 2*h+1
  start : ∃ rest, xs = 0 :: 2 :: rest
  lastHigh : ∃ rest p q, xs = rest ++ [p,q] ∧ p < 5
  bound : xs.all (fun p => decide (p ≤ 5)) = true
  gaps : spaced (xs ++ [0,2]) (carries h ++ [0]) = true

/-- Adding one period does not depend on the subsequent ending. -/
theorem add_block (xs : List Nat) (h : Nat) (pos : 0 < h)
    (ok : Valid xs h) : Valid (block ++ xs) (h+3) := by
  constructor
  · simp [block,ok.size]
    <;> omega
  · exact ⟨_,rfl⟩
  · obtain ⟨rest,p,q,eq,hp⟩ := ok.lastHigh
    exact ⟨block ++ rest,p,q,by rw [eq,List.append_assoc],hp⟩
  · exact ok.bound
  · obtain ⟨rest,rfl⟩ := ok.start
    cases h with
    | zero => omega
    | succ i => exact ok.gaps

theorem all_words : ∀ h : Nat, 0 < h → Valid (word h) h
  | 0, pos => by omega
  | 1, _ => ⟨rfl,⟨[5],rfl⟩,⟨[0],2,5,rfl,by decide⟩,rfl,rfl⟩
  | 2, _ => ⟨rfl,⟨[5,0,3],rfl⟩,⟨[0,2,5],0,3,rfl,by decide⟩,rfl,rfl⟩
  | 3, _ => ⟨rfl,⟨[5,1,0,4,3],rfl⟩,⟨[0,2,5,1,0],4,3,rfl,by decide⟩,rfl,rfl⟩
  | h+4, _ => add_block _ (h+1) (by omega) (all_words (h+1) (by omega))

#print axioms all_words

end Ngon.Triples
