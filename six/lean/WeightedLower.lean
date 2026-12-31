import WeightedViews
import Obstruction

/-!
# The lower bound also holds for signed covers

Even with negative weights, a common period coprime to the side count
imposes the same lower bound as for an ordinary dissection.
-/
noncomputable section
namespace Ngon.Six.Views
open Set RegThree
open Transport (ink OffLines Step)
open OddFour (Flat body)
open scoped ComplexConjugate Classical

variable {ι : Type*} {n q : ℕ} {g : ι → Iso} {f : ℂ → ℤ}

def Common (g : ι → Iso) (q : ℕ) :=
  ∀ (i j : ι) (t a : ℂ), (∀ z, g j z = t + a * g i z) → a^q = 1

def toPlane (g : ι → Iso) (i : ι) : Motion :=
  (coords.trans (g i)).trans coords.symm

theorem from_plane (g : ι → Iso) : converted (toPlane g) = g := by
  funext i
  ext z : 1
  simp [converted,toPlane]

theorem Common.period (hg : Common g q) : Period (toPlane g) q := by
  intro i j t a h
  apply hg i j t a
  intro z
  simpa [toPlane] using h (coords.symm z)

theorem iso_flat (m : Iso) : Flat m := by
  obtain ⟨a,s,h⟩ := iso_form m
  rw [funext h]
  cases s
  · exact (Flat.const _).add (Flat.id.mul _)
  · exact (Flat.const _).add (Flat.star.mul _)

theorem thick (hn : 5 ≤ n) : (interior (frame n 1)).Nonempty := by
  rw [← body_frame (by omega : 0 < n)]
  have he : interior (body n) =
      Pentagon.complexToPlane ⁻¹' interior (OddFour.polygon n) :=
    (Pentagon.complexToPlane.toHomeomorph.preimage_interior _).symm
  rw [he]
  obtain ⟨y,hy⟩ := OddFour.polygon_interior_nonempty (show 3 ≤ n by omega)
  exact ⟨Pentagon.complexToPlane.symm y,by
    rwa [mem_preimage,Pentagon.complexToPlane.apply_symm_apply]⟩

variable [Fintype ι]

/-- A finite signed polygonal pattern under a specified list of
isometries. Confinement is required even on the boundary lines. -/
structure SignedCount (n : ℕ) (g : ι → Iso) (f : ℂ → ℤ) : Prop where
  step : Step f
  inside : ∀ z, f z ≠ 0 → ∀ i, g i z ∈ body n
  cover : OffLines fun z => ∑ i, f ((g i).symm z) = ink (body n) z

theorem SignedCount.regions (h : SignedCount n g f) (hn : 3 ≤ n) (u : ι) :
    ∃ p, LinearRegions p ∧ Counts n (adjusted (toPlane g) u) p := by
  have hc : Counts n g f := by
    unfold Counts
    rw [← body_frame (by omega : 0 < n)]
    exact generic_of_lines h.cover
  obtain ⟨p,hp,he⟩ := closed_regions hn (h.step.pre (iso_flat (g u).symm)) (by
    intro z hz
    simpa using h.inside _ hz u)
  refine ⟨p,hp,?_⟩
  unfold adjusted
  rw [from_plane]
  exact (hc.adjust u).change he

theorem SignedCount.lower_bound (h : SignedCount n g f)
    (hn : 5 ≤ n) (hk : 3 ≤ Fintype.card ι) (hq : 0 < q) (hg : Nat.Coprime q n)
    (hf : Common g q) :
    Nat.totient n ≤ Fintype.card ι ∧
    (∀ k m : ℕ, n = k * m → Odd m → 1 < m → Nat.totient n < Fintype.card ι) := by
  have hn' : 0 < n := by omega
  let : NeZero q := ⟨hq.ne'⟩
  let : Countable (base q) := small_base hq
  let : Fintype (Spin q) := Fintype.ofFinite _
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨p,hp,ht⟩ := h.regions (by omega) u
  obtain ⟨c,D,hc,ha,hb,he⟩ := representation hf.period n hq u
  have sol := ht.solution (by omega) hq hg hc ha he (thick hn) hp
  have hr := root_primitive hn'
  have hm := clear_minor hn hr
  have hi := base_indep hn' hq hg
  refine ⟨needs_more sol hc hm hk hb (fun _ => hit_bit _ _) hi, ?_⟩
  intro k m heq ho hlt
  have hpos : 0 < k := by
    by_contra! hl
    rw [show k = 0 by omega, zero_mul] at heq
    omega
  exact needs_extra sol hc hm hk hb (fun _ => hit_bit _ _) hi hr heq hpos ho hlt

theorem SignedCount.prime (h : SignedCount n g f) (hn : 5 ≤ n) (hp : n.Prime)
    (hk : 3 ≤ Fintype.card ι) (hk' : Fintype.card ι < n) (hq : 0 < q) (hf : Common g q) :
    n ∣ q := by
  by_contra hq'
  have hg : q.Coprime n := (hp.coprime_iff_not_dvd.mpr hq').symm
  have hlt := (h.lower_bound hn hk hq hg hf).2 1 n (one_mul _).symm
    (hp.odd_of_ne_two (by omega)) (by omega)
  rw [Nat.totient_prime hp] at hlt
  omega

end Ngon.Six.Views
