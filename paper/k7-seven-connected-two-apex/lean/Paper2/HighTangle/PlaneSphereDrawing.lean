module

public import Paper2.HighTangle.CleanDiscWallDrawing
public import Paper2.HighTangle.DrawnPaths
public import GraphMinor.GM16.EmbeddedLineGraphDrawing
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Compactify a fixed plane drawing while retaining its literal vertex
positions and edge lines. The point at infinity is outside the drawing. -/
theorem sphere_drawing_of_plane_embedding [Finite V] (d : PlaneEmbedding G univ) :
    ∃ Γ : GraphDrawing (Graph.ofSimpleGraph G) (OnePoint EuclideanPlane),
      (∀ v : V, (SurfaceGraphDrawing.ofGraphDrawing Γ).vertexPoint v = sph (d.pt v)) ∧
      ∀ u v (e : G.Adj u v), closure ((SurfaceGraphDrawing.ofGraphDrawing Γ).edge
        ⟨s(u, v), e⟩).val = sph '' d.line u v := by
  classical
  let H := Graph.ofSimpleGraph G
  let L : Sym2 V → Set ℂ := Sym2.lift ⟨d.line, d.line_comm⟩
  have hNoLoop (e : Sym2 V) (a : V) : ¬ H.IsLoopAt e a := by
    intro h
    change e = s(a, a) ∧ e ∈ G.edgeSet at h
    exact G.irrefl (G.mem_edgeSet.1 (show s(a, a) ∈ G.edgeSet from h.1 ▸ h.2))
  have hLine : ∀ e ∈ H.edgeSet, ∀ a b, H.IsLink e a b →
      IsLineWithEnds (L e) (d.pt a) (d.pt b) := by
    intro e _ a b h
    change e = s(a, b) ∧ e ∈ G.edgeSet at h
    rw [h.1]
    exact d.isLine a (mem_univ _) b (mem_univ _) (G.mem_edgeSet.1 (h.1 ▸ h.2))
  have hVertex : ∀ e ∈ H.edgeSet, ∀ v ∈ H.vertexSet, d.pt v ∈ L e → H.Inc e v := by
    intro e hE v _ hv
    obtain ⟨a, b, he, h⟩ := H.exists_isLink_of_mem_edgeSet hE
    change e = s(a, b) at he
    subst e
    rcases d.avoid a (mem_univ _) b (mem_univ _) (G.mem_edgeSet.1 h) v (mem_univ _) hv with rfl | rfl
    · exact ⟨b, rfl, h⟩
    · exact ⟨a, Sym2.eq_swap, h⟩
  have hMeet : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → L e ∩ L f ⊆ d.pt '' H.vertexSet := by
    intro e he f hf hne z hz
    obtain ⟨a, b, re, hab⟩ := H.exists_isLink_of_mem_edgeSet he
    obtain ⟨c, w, rf, hcw⟩ := H.exists_isLink_of_mem_edgeSet hf
    change e = s(a, b) at re
    change f = s(c, w) at rf
    subst e
    subst f
    obtain ⟨v, _, hv⟩ := d.inter a (mem_univ _) b (mem_univ _) c (mem_univ _) w (mem_univ _)
      (G.mem_edgeSet.1 hab) (G.mem_edgeSet.1 hcw) hne hz
    exact ⟨v, mem_univ _, hv⟩
  obtain ⟨Γ, _, hpt, he⟩ := GM16.exists_graphDrawing_of_embedded_lines
    H (Set.toFinite _) (Set.toFinite _) d.pt d.injOn L hNoLoop hLine hVertex hMeet
    sph isOpenEmbedding_sph.isEmbedding
  exact ⟨Γ, fun v => hpt ⟨v, mem_univ _⟩, fun u v e => he ⟨s(u, v), e⟩⟩

end Paper2.HighTangle
