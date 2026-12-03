module

public import Paper2.ExtGST.DrawingLabels
public import Paper2.ExtGST.Lift

@[expose] public section

namespace Paper2.ExtGST

open Set Graph SimpleGraph GraphMinor GM22 HighTangle

variable {V : Type} {G : SimpleGraph V}

theorem subgraphGraph_mono {A B : G.Subgraph} (h : A ≤ B) :
    subgraphGraph A ≤ subgraphGraph B :=
  ⟨h.1, fun _ _ _ hl => subgraphGraph_isLink.2
    ⟨(subgraphGraph_isLink.1 hl).1, h.2 (subgraphGraph_isLink.1 hl).2⟩⟩

theorem edgeSet_subgraphGraph (B : G.Subgraph) : E(subgraphGraph B) = B.edgeSet := by
  ext e
  obtain ⟨u, v, rfl⟩ := e.exists_rep
  constructor
  · intro he
    obtain ⟨a, b, hl⟩ := (subgraphGraph B).exists_isLink_of_mem_edgeSet he
    obtain ⟨heq, hadj⟩ := subgraphGraph_isLink.1 hl
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Subgraph.mem_edgeSet.2 hadj
    · exact Subgraph.mem_edgeSet.2 hadj.symm
  · intro he
    exact (subgraphGraph_isLink.2 ⟨rfl, Subgraph.mem_edgeSet.1 he⟩).edge_mem

/-- A multigraph subgraph of a simple graph representation recovers
the corresponding simple subgraph, including isolated vertices. -/
def asSimpleSubgraph {B : G.Subgraph} {M : Graph V (Sym2 V)} (h : M ≤ subgraphGraph B) :
    G.Subgraph where
  verts := V(M)
  Adj u v := M.IsLink s(u, v) u v
  adj_sub h' := B.adj_sub (subgraphGraph_isLink.1 (h.isLink_mono h')).2
  edge_vert h' := h'.left_mem
  symm := ⟨fun u v h' => (Sym2.eq_swap (a := u) (b := v)) ▸ h'.symm⟩

theorem asSimpleSubgraph_le {B : G.Subgraph} {M : Graph V (Sym2 V)} (h : M ≤ subgraphGraph B) :
    asSimpleSubgraph h ≤ B :=
  ⟨h.vertexSet_mono, fun {_ _} h' => (subgraphGraph_isLink.1 (h.isLink_mono h')).2⟩

theorem subgraphGraph_asSimpleSubgraph {B : G.Subgraph} {M : Graph V (Sym2 V)}
    (h : M ≤ subgraphGraph B) : subgraphGraph (asSimpleSubgraph h) = M := by
  refine Graph.ext rfl fun e u v => ?_
  rw [subgraphGraph_isLink]
  refine ⟨fun ⟨he, hl⟩ => he.symm ▸ hl, fun hl => ?_⟩
  obtain rfl := (subgraphGraph_isLink.1 (h.isLink_mono hl)).1
  exact ⟨rfl, hl⟩

/-- The part of the original linkage outside the compass has no compass
edges and attaches only on the two rims. -/
def exteriorLinkage {p q : ℕ} (A : RailedAnnulus G p q) {X Y : Set V} (L : SourceLinkage G X Y) :
    G.Subgraph :=
  (L.carrier ⊓ (A.exterior ⊔ A.interiorPart)).deleteEdges A.compass.edgeSet

theorem exteriorLinkage_le {p q : ℕ} (A : RailedAnnulus G p q) {X Y : Set V}
    (L : SourceLinkage G X Y) : exteriorLinkage A L ≤ L.carrier :=
  (Subgraph.deleteEdges_le _).trans inf_le_left

theorem exteriorLinkage_disjoint_edges {p q : ℕ} (A : RailedAnnulus G p q) {X Y : Set V}
    (L : SourceLinkage G X Y) : Disjoint (exteriorLinkage A L).edgeSet A.compass.edgeSet := by
  refine disjoint_left.2 ?_
  intro e
  obtain ⟨u, v, rfl⟩ := e.exists_rep
  exact fun he ha => (Subgraph.deleteEdges_adj _ _ _).1
    (Subgraph.mem_edgeSet.1 he) |>.2 ha

theorem exteriorLinkage_contact {p q : ℕ} (A : RailedAnnulus G p q) {X Y : Set V}
    (L : SourceLinkage G X Y) :
    (exteriorLinkage A L).verts ∩ A.compass.verts ⊆
      (A.ring ⟨0, by have := A.rings_ge; omega⟩).toSubgraph.verts ∪
        (A.ring ⟨p - 1, by have := A.rings_ge; omega⟩).toSubgraph.verts := by
  rintro x ⟨⟨_, he | hi⟩, hc⟩
  · exact Or.inl (A.exterior_contact ▸ (show x ∈ A.exterior.verts ∩ A.compass.verts from ⟨he, hc⟩))
  · exact Or.inr (A.interior_contact ▸ (show x ∈ A.interiorPart.verts ∩ A.compass.verts from ⟨hi, hc⟩))

theorem mem_exteriorLinkage_verts_of_notMem_compass {p q : ℕ} (A : RailedAnnulus G p q)
    {X Y : Set V} (L : SourceLinkage G X Y) {x : V} (hx : x ∈ L.carrier.verts)
    (hOff : x ∉ A.compass.verts) : x ∈ (exteriorLinkage A L).verts := by
  have ht : x ∈ (A.exterior ⊔ A.compass ⊔ A.interiorPart).verts :=
    A.covers.symm ▸ (show x ∈ (⊤ : G.Subgraph).verts from trivial)
  exact ⟨hx, ht.elim (fun h => Or.inl (h.resolve_right hOff)) Or.inr⟩

theorem carrier_le_compass_sup_exteriorLinkage {p q : ℕ} (A : RailedAnnulus G p q)
    {X Y : Set V} (L : SourceLinkage G X Y) : L.carrier ≤ A.compass ⊔ exteriorLinkage A L := by
  classical
  refine ⟨fun x hx => ?_, fun {u v} h => ?_⟩
  · by_cases hOff : x ∈ A.compass.verts
    · exact Or.inl hOff
    · exact Or.inr (mem_exteriorLinkage_verts_of_notMem_compass A L hx hOff)
  · by_cases hOff : A.compass.Adj u v
    · exact Or.inl hOff
    · have ht : (A.exterior ⊔ A.compass ⊔ A.interiorPart).Adj u v :=
        A.covers.symm ▸ (show (⊤ : G.Subgraph).Adj u v from L.carrier.adj_sub h)
      exact Or.inr ⟨⟨h, ht.elim (fun h' => Or.inl (h'.resolve_right hOff)) Or.inr⟩,
        fun hm => hOff (Subgraph.mem_edgeSet.1 hm)⟩

theorem mapEmbed_subgraphGraph_sup {α β : Type} (ιV : V ↪ α) (ιE : Sym2 V ↪ β)
    (A B : G.Subgraph) :
    (subgraphGraph (A ⊔ B)).mapEmbed ιV ιE =
      graphUnion ((subgraphGraph A).mapEmbed ιV ιE) ((subgraphGraph B).mapEmbed ιV ιE) := by
  have hA := mapEmbed_mono ιV ιE (subgraphGraph_mono (le_sup_left : A ≤ A ⊔ B))
  have hB := mapEmbed_mono ιV ιE (subgraphGraph_mono (le_sup_right : B ≤ A ⊔ B))
  refine Graph.ext (by simp [vertexSet_graphUnion, image_union, subgraphGraph]) fun e u v => ?_
  rw [isLink_graphUnion_of_compatible (Compatible.of_le_le hA hB)]
  constructor
  · rintro ⟨e', u', v', hl, rfl, rfl, rfl⟩
    obtain ⟨rfl, h⟩ := subgraphGraph_isLink.1 hl
    exact h.elim (fun h' => Or.inl ⟨_, _, _, subgraphGraph_isLink.2 ⟨rfl, h'⟩, rfl, rfl, rfl⟩)
      (fun h' => Or.inr ⟨_, _, _, subgraphGraph_isLink.2 ⟨rfl, h'⟩, rfl, rfl, rfl⟩)
  · exact fun h => h.elim (fun ha => hA.isLink_mono ha) (fun hb => hB.isLink_mono hb)

end Paper2.ExtGST
