module

public import Paper2.HighTangle.ReceiverObstructionChains
public import Paper2.HighTangle.ReceiverReconstructedNest

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM09

/-- Reassembling the actual combed chains gives an acyclic witness
with a five-leaf bound for every component. -/
theorem ReceiverObstructionPaths.combed_forest {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Society V (Sym2 V)} (D : ReceiverObstructionPaths S)
    (C : ReceiverWitnessChains D.P D.a D.b (fun i => D.labels ∩ (D.P i).vertexSet))
    (W : ∀ i, G.Walk (C.first i) (C.last i)) (simple : ∀ i, (W i).IsPath)
    (registered : ∀ i, walkVertices (W i) ∩ D.labels = {C.first i, C.last i})
    (meet : ∀ i j, i ≠ j → walkVertices (W i) ∩ walkVertices (W j) ⊆
      {C.first i, C.last i} ∩ {C.first j, C.last j}) :
    let B := ⨆ i, (W i).toSubgraph
    B.spanningCoe.IsAcyclic ∧ ∀ K : B.spanningCoe.ConnectedComponent,
      {v ∈ K.supp | Paper2.degree B.spanningCoe v = 1}.ncard ≤ 5 := by
  intro B
  choose Q path vertex edge using fun i => receiver_path_of_walk (K := Graph.ofSimpleGraph G)
    (W i) (simple i) (fun v _ => mem_univ v) (fun {_ _} _ adj => ⟨rfl, G.mem_edgeSet.2 adj⟩)
  obtain ⟨R, hR, _, rEdge, incidence, meetings⟩ := C.replay_incidence D.ends (Graph.ofSimpleGraph G) id
    (fun _ _ _ _ h => h) Q path
    (fun i j h => by rw [vertex i, vertex j]; exact meet i j h)
    (fun i => by rw [image_id, vertex i]; exact (registered i).subset)
  choose P simpleP vertices edges using fun i => receiver_literal_chain_walk (hR i)
  have replay := D.replayForest id (fun _ _ _ _ eq => eq) P simpleP
    (fun i => by rw [walkVertices, vertices i, incidence i])
    (fun i j h => by simp only [walkVertices, vertices, meetings i j h])
  have qEdge (j : C.index) : (Q j).edgeSet = (W j).edgeSet := edge j
  have pEdge (i : Fin D.n) : (P i).edgeSet = (R i).edgeSet := edges i
  have edgeSet : B.spanningCoe.edgeSet = {e | ∃ i, e ∈ (P i).edges} := by
    change ((⨆ i, (W i).toSubgraph).spanningCoe).edgeSet = _
    rw [Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_iSup]
    ext e
    constructor
    · intro he
      obtain ⟨j, hj⟩ := mem_iUnion.1 he
      have onQ : e ∈ (Q j).edgeSet := (qEdge j).symm ▸ Walk.edgeSet_toSubgraph _ ▸ hj
      have onR : e ∈ (R (C.parent j)).edgeSet :=
        (rEdge _).symm ▸ mem_iUnion₂.2 ⟨j, rfl, onQ⟩
      exact ⟨C.parent j, Walk.mem_edgeSet.1 ((pEdge _).symm ▸ onR)⟩
    · rintro ⟨i, he⟩
      have onR : e ∈ (R i).edgeSet := pEdge i ▸ Walk.mem_edgeSet.2 he
      obtain ⟨j, _, hj⟩ := mem_iUnion₂.1 (rEdge i ▸ onR)
      exact mem_iUnion.2 ⟨j, (Walk.edgeSet_toSubgraph _).symm ▸ qEdge j ▸ hj⟩
  have graph : fromEdgeSet {e | ∃ i, e ∈ (P i).edges} = B.spanningCoe := by
    rw [← edgeSet, fromEdgeSet_edgeSet]
  rw [graph] at replay
  exact replay

end Paper2.HighTangle
