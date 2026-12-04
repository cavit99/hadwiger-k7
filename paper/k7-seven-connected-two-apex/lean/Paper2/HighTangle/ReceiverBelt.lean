module

public import Paper2.HighTangle.ReceiverCombing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {p q : ℕ}

/-- An interior point of an embedded compass edge identifies the edge
uniquely. Thus an edge that meets the combed belt in an interior point
is an actual edge of one of the rails. -/
theorem RailedAnnulus.combed_edge_on_rail (A : RailedAnnulus G p q) (hp : 5 ≤ p)
    {B : G.Subgraph}
    (combed : A.image B ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph)
    {u v : V} (e : B.Adj u v) (h : A.compass.Adj u v)
    (meets : ((A.drawing.line u v \ {A.drawing.pt u, A.drawing.pt v}) ∩
      A.middleFive hp).Nonempty) :
    ∃ j, (A.rail j).toSubgraph.Adj u v := by
  obtain ⟨z, ⟨hz, noEnd⟩, hbelt⟩ := meets
  have inside : z ∈ A.image B :=
    Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨⟨e, h⟩, hz⟩⟩⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (combed ⟨inside, hbelt⟩)
  rcases hj with ⟨w, ⟨_, hw⟩, rfl⟩ | line
  · have endpt := A.drawing.avoid u (A.compass.edge_vert h) v (A.compass.edge_vert h.symm)
      h w hw hz
    exact (noEnd (endpt.elim (fun eq => Or.inl (congrArg A.drawing.pt eq))
      (fun eq => Or.inr (congrArg A.drawing.pt eq)))).elim
  · obtain ⟨a, ha⟩ := mem_iUnion.1 line
    obtain ⟨b, hb⟩ := mem_iUnion.1 ha
    obtain ⟨⟨rail, hab⟩, hline⟩ := mem_iUnion.1 hb
    have pair : s(u, v) = s(a, b) := by
      by_contra distinct
      obtain ⟨w, ⟨hw, _⟩, eq⟩ := A.drawing.inter
        u (A.compass.edge_vert h) v (A.compass.edge_vert h.symm)
        a (A.compass.edge_vert hab) b (A.compass.edge_vert hab.symm) h hab distinct ⟨hz, hline⟩
      exact noEnd (hw.elim (fun he => Or.inl (eq.symm ▸ congrArg A.drawing.pt he))
        (fun he => Or.inr (eq.symm ▸ congrArg A.drawing.pt he)))
    rcases Sym2.eq_iff.1 pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨j, rail⟩
    · exact ⟨j, rail.symm⟩

/-- Each retained compass vertex inside the middle belt lies on exactly
one original rail. The conclusion concerns the literal rail vertices. -/
theorem RailedAnnulus.combed_vertex_on_unique_rail (A : RailedAnnulus G p q) (hp : 5 ≤ p)
    {B : G.Subgraph}
    (combed : A.image B ∩ A.middleFive hp ⊆ ⋃ i, A.image (A.rail i).toSubgraph)
    {v : V} (hB : v ∈ B.verts) (hA : v ∈ A.compass.verts)
    (hv : A.drawing.pt v ∈ A.middleFive hp) :
    ∃! j, v ∈ (A.rail j).toSubgraph.verts := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (combed ⟨Or.inl ⟨v, ⟨hB, hA⟩, rfl⟩, hv⟩)
  have hrail : v ∈ (A.rail j).toSubgraph.verts := by
    rcases hj with ⟨w, ⟨hw, hAw⟩, he⟩ | line
    · exact A.drawing.injOn hAw hA he ▸ hw
    · obtain ⟨a, ha⟩ := mem_iUnion.1 line
      obtain ⟨b, hb⟩ := mem_iUnion.1 ha
      obtain ⟨⟨e, h⟩, hz⟩ := mem_iUnion.1 hb
      rcases A.drawing.avoid a (A.compass.edge_vert h) b (A.compass.edge_vert h.symm) h v hA hz with
        rfl | rfl
      · exact Subgraph.edge_vert _ e
      · exact Subgraph.edge_vert _ e.symm
  exact ⟨j, hrail, fun i hi => by
    by_contra distinct
    exact disjoint_left.1 (A.rail_disjoint distinct) hi hrail⟩

end Paper2.HighTangle
