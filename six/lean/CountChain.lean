import InnerChain

/-!
# The compulsory correction to the middle count

There are two independent patterns. One starts triples in the first
direction. The other marks the last position of triples in the
second direction. Symmetry between the patterns is unnecessary.
-/
noncomputable section
namespace Ngon.Six.Seven
open Set Complex Metric
open OddFour (body root alpha)
open Transport (angle arc circle)
open scoped ComplexConjugate

variable {K : Type*}

structure Safe [Zero K] (d : ℝ) (f g : ℂ → K) : Prop where
  first : ∀ p, f p ≠ 0 → p ∈ P ∧ turn d p ∈ P ∧ turn d (turn d p) ∈ P
  last : ∀ p, g p ≠ 0 → p ∈ P ∧ (turn (-d)).symm p ∈ P ∧
    (turn (-d)).symm ((turn (-d)).symm p) ∈ P

def total [Add K] (d : ℝ) (f g : ℂ → K) (p : ℂ) :=
  (f p + f ((turn d).symm p) + f ((turn d).symm ((turn d).symm p))) +
  (g p + g (turn (-d) p) + g (turn (-d) (turn (-d) p)))

variable {d : ℝ} {x y z : ℂ}

theorem Blockers.identity [AddCommGroup K] {f g : ℂ → K} (a : Blockers d x y z)
    (s : Safe d f g) (hy : y = turn d x) (hz : z = turn (-d) y) :
    total d f g y = total d f g x + total d f g z + (f y + g y) := by
  have f₀ : f ((turn d).symm x) = 0 := by
    by_contra h
    exact a.before (s.first _ h).1
  have f₁ : f ((turn d).symm ((turn d).symm x)) = 0 := by
    by_contra h
    exact a.before (by simpa using (s.first _ h).2.1)
  have g₀ : g x = 0 := by
    by_contra h
    exact a.beforeH (s.last _ h).2.2
  have g₁ : g (turn (-d) x) = 0 := by
    by_contra h
    exact a.afterH (s.last _ h).1
  have g₂ : g (turn (-d) (turn (-d) x)) = 0 := by
    by_contra h
    exact a.afterH (by simpa using (s.last _ h).2.1)
  have f₂ : f z = 0 := by
    by_contra h
    exact a.last (s.first _ h).2.2
  have f₃ : f ((turn d).symm z) = 0 := by
    by_contra h
    exact a.beforeZ (s.first _ h).1
  have f₄ : f ((turn d).symm ((turn d).symm z)) = 0 := by
    by_contra h
    exact a.beforeZ (by simpa using (s.first _ h).2.1)
  have g₃ : g (turn (-d) z) = 0 := by
    by_contra h
    exact a.afterZ (s.last _ h).1
  have g₄ : g (turn (-d) (turn (-d) z)) = 0 := by
    by_contra h
    exact a.afterZ (by simpa using (s.last _ h).2.1)
  have he : (turn d).symm y = x := by rw [hy,IsometryEquiv.symm_apply_apply]
  simp only [total,he,← hz,f₀,f₁,f₂,f₃,f₄,g₀,g₁,g₂,g₃,g₄]
  abel

theorem Band.identity [AddCommGroup K] {f g : ℂ → K} (h : Band d x) (hd : 0 < d)
    (s : Safe d f g) (hy : y = turn d x) (hz : z = turn (-d) y) :
    total d f g y = total d f g x + total d f g z + (f y + g y) :=
  ((h.inside hd hy hz).2.2.2.block hd hy hz).identity s hy hz

theorem packing_bound {f g : ℂ → ℝ} (h : Band d x) (hd : 0 < d)
    (s : Safe d f g) (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p)
    (hy : y = turn d x) (hz : z = turn (-d) y) :
    total d f g x + total d f g z ≤ total d f g y := by
  rw [h.identity hd s hy hz]
  exact le_add_of_nonneg_right (add_nonneg (hf y) (hg y))

end Ngon.Six.Seven
