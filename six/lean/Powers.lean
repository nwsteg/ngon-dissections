import SignedBalance
import PrimeSigned

/-!
# The signed classification at powers of the prime

Throughout the range 3 ≤ k < p and e ≥ 1, signed covers of a regular
p-gon with common period p^e exist exactly for even k. So do covers of
the regular 2p-gon. The same motions attain the two positive cases at
once, with least period p.
-/
noncomputable section
namespace Ngon.Six.Powers
open RegThree (Iso)
open Many (Index Least)
open Views (Common SignedCount)
open scoped Classical
variable {p k q e : ℕ}

/-- Here q is a common period. No minimality is required. -/
def Cover (n k q : ℕ) :=
  ∃ (g : Fin k → Iso) (f : ℂ → ℤ), Common g q ∧ SignedCount n g f

def Pair (p k : ℕ) :=
  ∃ (g : Fin k → Iso) (f h : ℂ → ℤ),
    Least g p ∧ SignedCount p g f ∧ SignedCount (2*p) g h

theorem construct (hp : p.Prime) (hk : 3 ≤ k) (hl : k < p) (he : Even k) :
    Pair p k := by
  obtain ⟨r,hr⟩ := he
  have hu : 2 ≤ r := by omega
  obtain ⟨g,hg,h₀,f,h,_,_,hf,hh,_⟩ :=
    Bands.simultaneous hp hu (by omega) (by norm_num : (0:ℝ) < 1)
  let d : Fin k ≃ Index r := (Fintype.equivFinOfCardEq (α := Index r) (by omega : Fintype.card (Index r) = k)).symm
  refine ⟨g ∘ d,f,h,⟨h₀.1.reindex d,?_⟩,hf.reindex d,hh.reindex d⟩
  intro q hq
  apply h₀.2 q
  have he := hq.reindex d.symm
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using he

theorem Pair.both (h : Pair p k) (hd : p ∣ q) : Cover p k q ∧ Cover (2*p) k q := by
  obtain ⟨g,f,w,hg,hf,hw⟩ := h
  exact ⟨⟨_,_,hg.1.extend hd,hf⟩,⟨_,_,hg.1.extend hd,hw⟩⟩

theorem Cover.even {n : ℕ} (h : Cover n k (p^e)) (hn : 5 ≤ n) (hp : p.Prime)
    (hk : 3 ≤ k) (hl : k < p) : Even k := by
  obtain ⟨g,f,hg,hf⟩ := h
  simpa only [Fintype.card_fin] using hf.even hn hp
    (by simpa only [Fintype.card_fin] using hk)
    (by simpa only [Fintype.card_fin] using hl) hg

theorem classify (hp : p.Prime) (hk : 3 ≤ k) (hl : k < p) (he : 0 < e) :
    (Cover p k (p^e) ↔ Even k) ∧ (Cover (2*p) k (p^e) ↔ Even k) ∧
    (Pair p k ↔ Even k) := by
  have hn : 5 ≤ p := by
    have hne : p ≠ 4 := by intro h; subst p; revert hp; decide
    omega
  have hd : p ∣ p^e := dvd_pow_self _ he.ne'
  refine ⟨⟨fun h => h.even hn hp hk hl,fun h => ((construct hp hk hl h).both hd).1⟩,
    ⟨fun h => h.even (by omega) hp hk hl,fun h => ((construct hp hk hl h).both hd).2⟩,
    ⟨fun h => (h.both hd).1.even hn hp hk hl,construct hp hk hl⟩⟩

theorem natural (hp : p.Prime) (hk : 3 ≤ k) (hl : k < p) :
    (Cover p k p ↔ Even k) ∧ (Cover (2*p) k p ↔ Even k) ∧ (Pair p k ↔ Even k) := by
  simpa only [pow_one] using classify hp hk hl (by decide : 0 < 1)

end Ngon.Six.Powers
