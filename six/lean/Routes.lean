import Hub

/-!
# A constrained routing theorem

For sufficiently short turns, any two points of the closed region
related by the group admit a route with the prescribed displacement
and orientation. All internal positions are in the open region.
-/
noncomputable section
namespace Ngon.Six.Transport
open Set

variable {P : Set ℂ} {b θ : ℝ} {x y : ℂ} {j : ℤ}

theorem to_hub (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P depth x) :
    ∃ z, ‖z-centre b‖ ≤ stride θ ∧ Road b θ (interior P) x z 0 := by
  obtain ⟨z,hz,he⟩ := rounded hb h x
  exact ⟨z,hz,grid_route H hb h (hx.mono (by linarith [h.gap,h.width]))
    (near_room H hb h (by linarith [h.width])) he⟩

theorem core (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : Room P depth x) (hy : Room P depth y) (g : Related b θ x y j) :
    Road b θ (interior P) x y j := by
  obtain ⟨x',hx',p⟩ := to_hub H hb h hx
  obtain ⟨y',hy',q⟩ := to_hub H hb h hy
  have g' := (p.undo.related.seq g).seq q.related
  rw [zero_add,add_zero] at g'
  have hr := h.width
  have hz := (around_norm b θ j x').trans_le hx'
  have r := around_road H hb h (show ‖x'-centre b‖ ≤ 2*stride θ by linarith) j
  have s := hub_shift H hb h g' hz hy' (by rw [sub_self]; exact (grid b θ).zero_mem)
  have hp := p.append r (near_inside H hb h (by linarith))
  have hq := s.translated q.undo (near_inside H hb h (by linarith))
  simpa only [zero_add,add_zero] using hp.append hq (near_inside H hb h (by linarith))

theorem all_paths (H : Region P) (hb : Allowed b) (h : Small θ)
    (hx : x ∈ P) (hy : y ∈ P) (g : Related b θ x y j) :
    Road b θ (interior P) x y j := by
  obtain ⟨x',k,p,hx'⟩ := escape H hb h.pos h.short hx
  obtain ⟨y',l,q,hy'⟩ := escape H hb h.pos h.short hy
  have r := core H hb h hx' hy' ((p.related.back.seq g).seq q.related)
  have hd : 0 < depth := by linarith [h.gap,h.width]
  have pt := (p.append r (hx'.inside hd)).append q.reverse (hy'.inside hd)
  rwa [show k + (-k + j + l) + -l = j by abel] at pt

end Ngon.Six.Transport
