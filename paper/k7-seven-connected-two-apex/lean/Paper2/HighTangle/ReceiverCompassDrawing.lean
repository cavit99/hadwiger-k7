module

public import Paper2.HighTangle.ReceiverAnnularCut
public import Paper2.HighTangle.Combing
import GraphMinor.GM09.Section11b
import GraphMinor.GM11.RadialCorners
import GraphMinor.GM11.Walks
import GraphMinor.Planar.Defs

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface GraphMinor.HP25

variable {V : Type} {G : SimpleGraph V}

/-- Read a labelled graph below a simple graph as a simple-graph subgraph
on the same vertex and edge labels. -/
def receiverHostSubgraph {K : Graph V (Sym2 V)} (host : K ≤ Graph.ofSimpleGraph G) :
    G.Subgraph where
  verts := K.vertexSet
  Adj := fun u v => K.IsLink s(u, v) u v
  adj_sub := by
    intro u v h
    obtain ⟨_, edge⟩ := host.isLink_mono h
    exact G.mem_edgeSet.1 edge
  edge_vert := fun h => h.left_mem
  symm := ⟨by
    intro u v h
    rw [Sym2.eq_swap]
    exact h.symm⟩

theorem receiverHostSubgraph_edgeSet {K : Graph V (Sym2 V)} (host : K ≤ Graph.ofSimpleGraph G) :
    (receiverHostSubgraph host).edgeSet = K.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.Subgraph.mem_edgeSet]
    change K.IsLink s(u, v) u v ↔ s(u, v) ∈ K.edgeSet
    refine ⟨Graph.IsLink.edge_mem, fun he => (host.isLink_iff he).2 ?_⟩
    exact ⟨rfl, host.edgeSet_mono he⟩

/-- Convert the given graph drawing to the convention of the combing
theorem without changing any point or line of the compass. -/
theorem receiver_plane_embedding_on_host_labels {K : Graph V (Sym2 V)}
    (host : K ≤ Graph.ofSimpleGraph G) (Γ : GraphDrawing K ℂ) :
    ∃ d : PlaneEmbedding (receiverHostSubgraph host).spanningCoe K.vertexSet,
      d.U = graphDrawingSubgraphU Γ K ∧
      (∀ v : K.vertexSet, d.pt v.val = (Γ.iso.vertexEquiv v).val) ∧
      ∀ u v, d.line u v = closure (graphDrawingEdgeSet Γ s(u, v)) := by
  classical
  let pt (v : V) := if h : v ∈ K.vertexSet then (Γ.iso.vertexEquiv ⟨v, h⟩).val else 0
  let line (u v : V) := closure (graphDrawingEdgeSet Γ s(u, v))
  have p (v : V) (hv : v ∈ K.vertexSet) : pt v = (Γ.iso.vertexEquiv ⟨v, hv⟩).val := dite_eq_left hv
  have inj : InjOn pt K.vertexSet := by
    intro u hu v hv h
    rw [p u hu, p v hv] at h
    exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext h))
  have isV {v : V} (hv : v ∈ K.vertexSet) : pt v ∈ Γ.drawing.V := by
    rw [p v hv]
    exact (Γ.iso.vertexEquiv ⟨v, hv⟩).2
  have linked {u v : V} (h : K.IsLink s(u, v) u v) :
      Γ.drawing.toGraph.IsLink (graphDrawingEdgeSet Γ s(u, v)) (pt u) (pt v) := by
    rw [p u h.left_mem, p v h.right_mem, graphDrawingEdgeSet_eq Γ h.edge_mem]
    exact (Γ.iso.isLink_iff ⟨s(u,v), h.edge_mem⟩ ⟨u,h.left_mem⟩ ⟨v,h.right_mem⟩).1 h
  have ends {u v : V} (h : K.IsLink s(u, v) u v) :
      line u v ∩ Γ.drawing.V = {pt u, pt v} := (linked h).2.2.2
  have incid {u v w : V} (h : K.IsLink s(u, v) u v) (hw : w ∈ K.vertexSet)
      (hit : pt w ∈ line u v) : w = u ∨ w = v := by
    have h' : pt w ∈ ({pt u, pt v} : Set ℂ) := ends h ▸ ⟨hit, isV hw⟩
    exact h'.elim (fun eq => Or.inl (inj hw h.left_mem eq)) (fun eq => Or.inr (inj hw h.right_mem eq))
  have intersect {u v w x : V} (a : K.IsLink s(u, v) u v) (b : K.IsLink s(w, x) w x)
      (ne : s(u, v) ≠ s(w, x)) : line u v ∩ line w x ⊆ pt '' ({u, v} ∩ {w, x}) := by
    intro z hz
    have distinct : graphDrawingEdgeSet Γ s(u, v) ≠ graphDrawingEdgeSet Γ s(w, x) := by
      rw [graphDrawingEdgeSet_eq Γ a.edge_mem, graphDrawingEdgeSet_eq Γ b.edge_mem]
      exact fun eq => ne (congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext eq)))
    have zV := GM11.closure_inter_subset_V (linked a).1 (linked b).1 distinct hz
    obtain ⟨t, ht⟩ := Γ.iso.vertexEquiv.surjective ⟨z, zV⟩
    have pos := (p t.val t.2).trans (congrArg Subtype.val ht)
    exact ⟨t.val, ⟨incid a t.2 (pos.symm ▸ hz.1), incid b t.2 (pos.symm ▸ hz.2)⟩, pos⟩
  let d : PlaneEmbedding (receiverHostSubgraph host).spanningCoe K.vertexSet :=
    { pt := pt
      line := line
      finite := Γ.finite_V
      injOn := inj
      line_comm := fun u v => by dsimp only [line]; rw [Sym2.eq_swap]
      isLine := fun _ _ _ _ h => GM11.isLine_closure (linked h).1
        (fun eq => (G.ne_of_adj ((receiverHostSubgraph host).adj_sub h))
          (inj h.left_mem h.right_mem eq)) (ends h)
      inter := fun _ _ _ _ _ _ _ _ a b ne => intersect a b ne
      avoid := fun _ _ _ _ h _ hw => incid h hw }
  refine ⟨d, ?_, fun v => p _ v.2, fun _ _ => rfl⟩
  ext z
  constructor
  · rintro (⟨v, hv, rfl⟩ | inLine)
    · exact graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv ⟨hv, (p v hv).symm⟩
    · obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 inLine
      obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      obtain ⟨a, hz⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨s(u,v), (show K.IsLink s(u,v) u v from a).edge_mem, hz⟩)
  · intro hz
    rcases hz with hz | hz
    · obtain ⟨v, hv, hv', eq⟩ := mem_iUnion₂.1 hz
      exact Or.inl ⟨v, hv, (p v hv').trans eq⟩
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨u, v, a⟩ := K.exists_isLink_of_mem_edgeSet he
      obtain ⟨label, _⟩ := host.isLink_mono a
      subst e
      exact Or.inr (mem_iUnion₂.2 ⟨u, a.left_mem, mem_iUnion₂.2 ⟨v, a.right_mem, mem_iUnion.2 ⟨a, hz⟩⟩⟩)

end Paper2.HighTangle
