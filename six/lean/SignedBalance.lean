import Balance
import WeightedLower

/-!
# The orientation balance holds for signed covers

The full set of endpoint equations used in the balance argument is
available even for confined integer-weighted polygonal patterns.
-/
noncomputable section
namespace Ngon.Six.Views
open RegThree Balance
open scoped Classical
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {p n q e : ℕ}
variable {g : ι → Iso} {f : ℂ → ℤ}

theorem SignedCount.orientations_mod (h : SignedCount n g f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card ι) (hl : ¬p ∣ Fintype.card ι)
    (hf : Common g (p^e)) : Residue (toPlane g) p := by
  have hq : 0 < p^e := pow_pos hp.pos _
  let : NeZero (p^e) := ⟨hq.ne'⟩
  let : Fintype (Spin (p^e)) := Fintype.ofFinite _
  intro u
  obtain ⟨v,hv,ht⟩ := h.regions (by omega) u
  obtain ⟨c,A,hc,ha,_,he⟩ := representation hf.period n hq u
  exact twice hc he (Balance.force_mod hq rfl hp hn ha hk hl (ht.rows hn hc he (thick hn) hv))

theorem SignedCount.orientations (h : SignedCount n g f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card ι) (hl : Fintype.card ι < p)
    (hf : Common g (p^e)) : Split (toPlane g) :=
  (h.orientations_mod hn hp hk (Nat.not_dvd_of_pos_of_lt (by omega) hl) hf).small hl

theorem SignedCount.even (h : SignedCount n g f)
    (hn : 5 ≤ n) (hp : p.Prime) (hk : 3 ≤ Fintype.card ι) (hl : Fintype.card ι < p)
    (hf : Common g (p^e)) : Even (Fintype.card ι) :=
  (h.orientations hn hp hk hl hf).even (by omega)

theorem SignedCount.reindex (h : SignedCount n g f) (e : κ ≃ ι) :
    SignedCount n (g ∘ e) f := by
  refine ⟨h.step,fun z hz i => h.inside z hz (e i),?_⟩
  have he (z : ℂ) : ∑ i, f (((g ∘ e) i).symm z) = ∑ i, f ((g i).symm z) :=
    Equiv.sum_comp e (fun i => f ((g i).symm z))
  simp only [he]
  exact h.cover

omit [Fintype ι] [Fintype κ] in
theorem Common.reindex (h : Common g q) (e : κ ≃ ι) : Common (g ∘ e) q :=
  fun i j => h (e i) (e j)

omit [Fintype ι] in
theorem Common.extend (h : Common g n) (hd : n ∣ q) : Common g q := by
  obtain ⟨k,rfl⟩ := hd
  intro i j t a he
  rw [pow_mul,h i j t a he,one_pow]

end Ngon.Six.Views
