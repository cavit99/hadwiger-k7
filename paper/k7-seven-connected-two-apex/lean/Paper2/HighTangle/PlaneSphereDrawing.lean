module

public import Paper2.HighTangle.CleanDiscWallDrawing
public import Paper2.HighTangle.DrawnPaths
public import GraphMinor.GM16.EmbeddedLineGraphDrawing
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph Topology

variable {V : Type} {G : SimpleGraph V}

/-- Draw a fixed plane embedding in the chosen chart, keeping every
literal vertex position and edge line. -/
theorem drawing_of_plane_embedding_in_chart {S : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] (d : PlaneEmbedding G univ) (chart : ℂ → S) (hchart : IsEmbedding chart) :
    ∃ Γ : GraphDrawing (Graph.ofSimpleGraph G) S,
      (∀ v : V, (SurfaceGraphDrawing.ofGraphDrawing Γ).vertexPoint v = chart (d.pt v)) ∧
      ∀ u v (e : G.Adj u v), closure ((SurfaceGraphDrawing.ofGraphDrawing Γ).edge
        ⟨s(u, v), e⟩).val = chart '' d.line u v := by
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
    chart hchart
  exact ⟨Γ, fun v => hpt ⟨v, mem_univ _⟩, fun u v e => he ⟨s(u, v), e⟩⟩

/-- Compactify a fixed plane drawing while retaining its literal vertex
positions and edge lines. The point at infinity is outside the drawing. -/
theorem sphere_drawing_of_plane_embedding [Finite V] (d : PlaneEmbedding G univ) :
    ∃ Γ : GraphDrawing (Graph.ofSimpleGraph G) (OnePoint EuclideanPlane),
      (∀ v : V, (SurfaceGraphDrawing.ofGraphDrawing Γ).vertexPoint v = sph (d.pt v)) ∧
      ∀ u v (e : G.Adj u v), closure ((SurfaceGraphDrawing.ofGraphDrawing Γ).edge
        ⟨s(u, v), e⟩).val = sph '' d.line u v :=
  drawing_of_plane_embedding_in_chart d sph isOpenEmbedding_sph.isEmbedding

/-- If the plane embedding was obtained from a literal subgraph in the
chart, its spherical drawing is a subdrawing with the same edge sets. -/
theorem literal_subdrawing_in_chart {S W : Type} [TopologicalSpace S] [T2Space S] [Finite W]
    {F : SimpleGraph W} (D : SurfaceGraphDrawing S G) (i : F ↪g G)
    (d : PlaneEmbedding F univ) (chart : ℂ → S) (hchart : IsEmbedding chart)
    (hRange : D.drawing.U ⊆ range chart)
    (hPt : ∀ a, chart (d.pt a) = D.vertexPoint (i a))
    (hLine : ∀ a b, ∀ h : F.Adj a b, d.line a b = chart ⁻¹' closure (D.edge ⟨s(i a, i b), i.toHom.map_adj h⟩).val) :
    ∃ E : SurfaceGraphDrawing S F, E.drawing.IsSubdrawing D.drawing ∧
      (∀ a, E.vertexPoint a = D.vertexPoint (i a)) ∧
      ∀ a b, ∀ h : F.Adj a b, (E.edge ⟨s(a, b), h⟩).val = (D.edge ⟨s(i a, i b), i.toHom.map_adj h⟩).val := by
  obtain ⟨Γ, hV, hE⟩ := drawing_of_plane_embedding_in_chart d chart hchart
  let E := SurfaceGraphDrawing.ofGraphDrawing Γ
  have point (a : W) : E.vertexPoint a = D.vertexPoint (i a) := (hV a).trans (hPt a)
  have edge (a b : W) (h : F.Adj a b) :
      (E.edge ⟨s(a, b), h⟩).val = (D.edge ⟨s(i a, i b), i.toHom.map_adj h⟩).val := by
    let e : F.edgeSet := ⟨s(a, b), h⟩
    let f : G.edgeSet := ⟨s(i a, i b), i.toHom.map_adj h⟩
    have hc : closure (E.edge e).val = closure (D.edge f).val := by
      rw [hE a b h, hLine a b h, image_preimage_eq_inter_range,
        inter_eq_left.2 (D.drawing.closure_subset_U (D.edge f).property |>.trans hRange)]
    have hbE : closure (E.edge e).val ∩ E.drawing.V = {E.vertexPoint a, E.vertexPoint b} :=
      (E.isLink h).2.2.2
    have hbD : closure (D.edge f).val ∩ D.drawing.V = {D.vertexPoint (i a), D.vertexPoint (i b)} :=
      (D.isLink (i.toHom.map_adj h)).2.2.2
    rw [point, point, hc, ← hbD] at hbE
    change (E.edge e).val = (D.edge f).val
    rw [← E.drawing.closure_diff_V (E.edge e).property, ← D.drawing.closure_diff_V (D.edge f).property, hc]
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      refine ⟨hz, fun hv' => hv ?_⟩
      exact (show z ∈ closure (D.edge f).val ∩ E.drawing.V from hbE.symm ▸ ⟨hz, hv'⟩).2
    · rintro ⟨hz, hv⟩
      refine ⟨hz, fun hv' => hv ?_⟩
      exact (show z ∈ closure (D.edge f).val ∩ D.drawing.V from hbE ▸ ⟨hz, hv'⟩).2
  refine ⟨E, ⟨?_, ?_⟩, point, edge⟩
  · intro p hp
    obtain ⟨v, hv⟩ := E.vertex.surjective ⟨p, hp⟩
    have hp' : E.vertexPoint v = p := congrArg Subtype.val hv
    rw [← hp', point]
    exact (D.vertex (i v)).property
  · intro p hp
    obtain ⟨⟨e, he⟩, heq⟩ := E.edge.surjective ⟨p, hp⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h := G.mem_edgeSet.2 (i.toHom.map_adj (F.mem_edgeSet.1 he))
      have hp' : (E.edge ⟨s(a, b), he⟩).val = p := congrArg Subtype.val heq
      rw [← hp', edge a b (F.mem_edgeSet.1 he)]
      exact (D.edge ⟨_, h⟩).property

end Paper2.HighTangle
