module

public import Paper2.HighTangle.ReceiverRailFeet

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/-- Cut a combed graph at the edges directed towards the receiver.
The rim edges stay on the exterior side. The two pieces share exactly
the active ports and preserve all original edges with their labels. -/
theorem RailedAnnulus.cut_at_inward_ports {V : Type} [Finite V] {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (hp : 5 ≤ p) (r : Fin p) (inside : Set V) {B : G.Subgraph}
    (combed : A.image B ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph)
    (start : ∀ i, A.start i ∉ inside ∪ (A.ring r).toSubgraph.verts)
    (finish : ∀ i, A.finish i ∈ inside \ (A.ring r).toSubgraph.verts)
    (separated : ∀ i ⦃u v⦄, (A.rail i).toSubgraph.Adj u v →
      u ∉ (A.ring r).toSubgraph.verts → v ∉ (A.ring r).toSubgraph.verts →
      (u ∈ inside ↔ v ∈ inside))
    (strict : Disjoint inside (A.ring r).toSubgraph.verts)
    (crossing : ∀ ⦃u v⦄, B.Adj u v → u ∉ inside → v ∈ inside →
      u ∈ (A.ring r).toSubgraph.verts ∧ A.compass.Adj u v ∧
        ((A.drawing.line u v \ {A.drawing.pt u, A.drawing.pt v}) ∩ A.middleFive hp).Nonempty) :
    let ports := {v | v ∉ inside ∧ ∃ w ∈ inside, B.Adj v w}
    ∃ out part : G.Subgraph, out ⊔ part = B ∧ Disjoint out.edgeSet part.edgeSet ∧
      out.verts = B.verts \ inside ∧ part.verts = (B.verts ∩ inside) ∪ ports ∧
      out.verts ∩ part.verts = ports ∧ ports ⊆ (A.ring r).toSubgraph.verts ∧ ports.ncard ≤ q ∧
      ∃ rail : ports ↪ Fin q, ∀ x : ports,
        ∃ y ∈ inside \ (A.ring r).toSubgraph.verts, (A.rail (rail x)).toSubgraph.Adj x.val y ∧
          ∀ z, part.Adj x.val z ↔ z = y := by
  classical
  intro ports
  have allPorts : ports ⊆ B.verts := by
    rintro v ⟨_, w, _, e⟩
    exact B.edge_vert e
  have rimPorts : ports ⊆ (A.ring r).toSubgraph.verts := by
    rintro v ⟨hv, w, hw, e⟩
    exact (crossing e hv hw).1
  have onRails := A.combed_inward_port_rails hp r inside combed start finish separated ports (by
    rintro v ⟨hv, w, hw, e⟩
    obtain ⟨hr, he, trace⟩ := crossing e hv hw
    exact ⟨hr, w, ⟨hw, fun ht => disjoint_left.1 strict hw ht⟩, e, he, trace⟩)
  obtain ⟨rail, exit⟩ := onRails
  have count : ports.ncard ≤ q := by
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using Nat.card_le_card_of_injective rail rail.injective
  let out := B.induce (B.verts \ inside)
  let part := (B.deleteEdges out.edgeSet).induce ((B.verts ∩ inside) ∪ ports)
  have out_le : out ≤ B := ⟨sdiff_subset, fun _ _ h => h.2.2⟩
  have part_le : part ≤ B :=
    ⟨union_subset inter_subset_left allPorts, fun _ _ h => h.2.2.1⟩
  have portNext (x : ports) : ∃ y ∈ inside \ (A.ring r).toSubgraph.verts,
      (A.rail (rail x)).toSubgraph.Adj x.val y ∧ ∀ z, part.Adj x.val z ↔ z = y := by
    let i := rail x
    let rim := (A.ring r).toSubgraph.verts
    have onRail (z : V) (hz : z ∈ inside) (e : B.Adj x.val z) :
        (A.rail i).toSubgraph.Adj x.val z := by
      obtain ⟨_, hc, tr⟩ := crossing e x.2.1 hz
      obtain ⟨j, edge⟩ := A.combed_edge_on_rail hp combed e hc tr
      obtain ⟨_, _, known⟩ := exit x
      have eq : j = i := by
        by_contra ne
        exact disjoint_left.1 (A.rail_disjoint ne) ((A.rail j).toSubgraph.edge_vert edge)
          ((A.rail i).toSubgraph.edge_vert known)
      exact eq ▸ edge
    obtain ⟨w, hw, edge⟩ := x.2.2
    have wRail := onRail w hw edge
    have hw' : w ∈ inside \ rim := ⟨hw, fun h => disjoint_left.1 strict hw h⟩
    obtain ⟨u, v, Q, _, contact⟩ := A.segment r i
    obtain ⟨_, _, b, _, _, uniq⟩ := unique_inward_edge_of_rail (A.rail i) (A.rail_path i)
      Q (contact ▸ inf_le_right) rim inside (by
        intro z
        rw [← Walk.mem_verts_toSubgraph, contact, Subgraph.verts_inf, mem_inter_iff,
          ← Walk.mem_verts_toSubgraph, and_comm]) (start i) (finish i) (separated i)
    have eqw : w = b := (uniq x.val (rimPorts x.2) w hw' wRail).2
    refine ⟨w, hw', wRail, fun z => ⟨?_, ?_⟩⟩
    · intro e
      have hz : z ∈ inside := by
        by_contra absent
        exact e.2.2.2 ⟨⟨allPorts x.2, x.2.1⟩, ⟨B.edge_vert (part_le.2 e).symm, absent⟩, part_le.2 e⟩
      have hz' : z ∈ inside \ rim := ⟨hz, fun h => disjoint_left.1 strict hz h⟩
      exact ((uniq x.val (rimPorts x.2) z hz' (onRail z hz (part_le.2 e))).2).trans eqw.symm
    · rintro rfl
      exact ⟨Or.inr x.2, Or.inl ⟨B.edge_vert edge.symm, hw⟩, edge, fun h => (out.edge_vert h.symm).2 hw⟩
  refine ⟨out, part, ?_, ?_, rfl, rfl, ?_, rimPorts, count, rail, portNext⟩
  · refine Subgraph.ext ?_ (funext₂ fun u v => propext ?_)
    · refine subset_antisymm (sup_le out_le part_le).1 ?_
      intro v hv
      change v ∈ out.verts ∪ part.verts
      by_cases hi : v ∈ inside
      · exact Or.inr (Or.inl ⟨hv, hi⟩)
      · exact Or.inl ⟨hv, hi⟩
    · refine ⟨fun e => (sup_le out_le part_le).2 e, ?_⟩
      intro e
      by_cases hu : u ∈ inside <;> by_cases hv : v ∈ inside
      · exact Subgraph.sup_adj.2 (Or.inr ⟨Or.inl ⟨B.edge_vert e, hu⟩,
          Or.inl ⟨B.edge_vert e.symm, hv⟩, e, fun he => (out.edge_vert he).2 hu⟩)
      · exact Subgraph.sup_adj.2 (Or.inr ⟨Or.inl ⟨B.edge_vert e, hu⟩,
          Or.inr ⟨hv, u, hu, e.symm⟩, e, fun he => (out.edge_vert he).2 hu⟩)
      · exact Subgraph.sup_adj.2 (Or.inr ⟨Or.inr ⟨hu, v, hv, e⟩,
          Or.inl ⟨B.edge_vert e.symm, hv⟩, e, fun he => (out.edge_vert he.symm).2 hv⟩)
      · exact Subgraph.sup_adj.2 (Or.inl ⟨⟨B.edge_vert e, hu⟩, ⟨B.edge_vert e.symm, hv⟩, e⟩)
  · refine disjoint_left.2 ?_
    intro e he hp'
    induction e using Sym2.inductionOn with
    | _ u v => exact hp'.2.2.2 he
  · ext v
    constructor
    · rintro ⟨h, hin | hp'⟩
      · exact (h.2 hin.2).elim
      · exact hp'
    · intro hv
      exact ⟨⟨allPorts hv, hv.1⟩, Or.inr hv⟩

end Paper2.HighTangle
