module

public import Paper2.ExtGST.Effect
public import Paper2.HighTangle.Combing

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor Surface GM06 GM09 GM22 SimpleGraph HighTangle

variable {V : Type} {G : SimpleGraph V}

/-- Represent a simple subgraph, retaining its actual vertex set. -/
def subgraphGraph (B : G.Subgraph) : Graph V (Sym2 V) :=
  (Graph.ofSimpleGraph B.spanningCoe).induce B.verts

private theorem subgraphGraph_isLink {B : G.Subgraph} {e : Sym2 V} {a b : V} :
    (subgraphGraph B).IsLink e a b ↔ e = s(a, b) ∧ B.Adj a b := by
  change ((e = s(a, b) ∧ e ∈ B.spanningCoe.edgeSet) ∧ a ∈ B.verts ∧ b ∈ B.verts) ↔ _
  constructor
  · rintro ⟨⟨rfl, he⟩, _, _⟩
    exact ⟨rfl, B.spanningCoe.mem_edgeSet.1 he⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨rfl, B.spanningCoe.mem_edgeSet.2 h⟩, B.edge_vert h, B.edge_vert h.symm⟩

private theorem exists_graphWalk_of_toSubgraph_le {B : G.Subgraph} {a b : V}
    (W : G.Walk a b) (hW : W.toSubgraph ≤ B) :
    Nonempty (GraphWalk (subgraphGraph B) a b) := by
  induction W with
  | nil => exact ⟨.nil (hW.1 (by simp [Walk.toSubgraph]))⟩
  | cons h W ih =>
    have hHead : G.subgraphOfAdj h ≤ (Walk.cons h W).toSubgraph := le_sup_left
    have hA := (hHead.trans hW).2 (subgraphOfAdj_adj_self h)
    have hTail : W.toSubgraph ≤ (Walk.cons h W).toSubgraph := le_sup_right
    obtain ⟨w⟩ := ih (hTail.trans hW)
    exact ⟨.cons (subgraphGraph_isLink.2 ⟨rfl, hA⟩) w⟩

private theorem exists_simpleGraph_walk_of_le {B : G.Subgraph} {M : Graph V (Sym2 V)}
    (hM : M ≤ subgraphGraph B) {a b : V} (W : GraphWalk M a b) :
    ∃ w : G.Walk a b, w.support = W.support ∧ w.toSubgraph ≤ B := by
  induction W with
  | nil h =>
    refine ⟨.nil, rfl, ?_⟩
    exact (singletonSubgraph_le_iff _ B).2 (hM.vertexSet_mono h)
  | cons h W ih =>
    obtain ⟨w, hw, hwB⟩ := ih
    have hB := (subgraphGraph_isLink.1 (hM.isLink_mono h)).2
    refine ⟨.cons (B.adj_sub hB) w, ?_, ?_⟩
    · simp [hw]
    · exact sup_le ((subgraphOfAdj_le_iff _ B).2 hB) hwB

private theorem carrier_reaches_finish {X Y : Set V} (L : SourceLinkage G X Y) (x : X) :
    AreConnectedIn (subgraphGraph L.carrier) x.val (L.finish x) := by
  have hw : (L.walk x).toSubgraph ≤ L.carrier := le_iSup (fun i => (L.walk i).toSubgraph) x
  have ⟨w⟩ := exists_graphWalk_of_toSubgraph_le (L.walk x) hw
  exact areConnectedIn_iff_walk.2
    ⟨w.mem_vertexSet_of_mem_support w.start_mem_support,
      w.mem_vertexSet_of_mem_support w.end_mem_support, ⟨w⟩⟩

private theorem carrier_separates_starts {X Y : Set V} (L : SourceLinkage G X Y) :
    Pairwise fun i j : X => ¬ AreConnectedIn (subgraphGraph L.carrier) i.val j.val := by
  intro i j hij hconn
  obtain ⟨_, _, ⟨w⟩⟩ := areConnectedIn_iff_walk.1 hconn
  have step {u v : V} {e : Sym2 V}
      (h : (subgraphGraph L.carrier).IsLink e u v) (hu : u ∈ (L.walk i).support) :
      v ∈ (L.walk i).support := by
    obtain ⟨k, hk⟩ := Subgraph.iSup_adj.1 (subgraphGraph_isLink.1 h).2
    have hku := (L.walk k).mem_verts_toSubgraph.1 ((L.walk k).toSubgraph.edge_vert hk)
    have hik : i = k := by
      by_contra hne
      exact disjoint_left.1 (L.disjoint hne) hu hku
    subst k
    exact (L.walk i).mem_verts_toSubgraph.1 ((L.walk i).toSubgraph.edge_vert hk.symm)
  have follows {u v : V} (W : GraphWalk (subgraphGraph L.carrier) u v)
      (hu : u ∈ (L.walk i).support) : v ∈ (L.walk i).support := by
    induction W with
    | nil _ => exact hu
    | cons h _ ih => exact ih (step h hu)
  exact disjoint_left.1 (L.disjoint hij) (follows w (L.walk i).start_mem_support)
    (L.walk j).start_mem_support

/-- A terminal effect certificate in a restricted host yields a source
linkage with the original finish map and its carrier in that host. -/
theorem sourceLinkage_of_sameEffectOn {X Y : Set V} (L : SourceLinkage G X Y)
    {B : G.Subgraph} {M : Graph V (Sym2 V)} (hM : M ≤ subgraphGraph B)
    {Z : Set V} (hX : X ⊆ Z) (hY : range L.finish ⊆ Z)
    (heff : HasSameEffectOn M (subgraphGraph L.carrier) Z) :
    ∃ R : SourceLinkage G X Y, R.finish = L.finish ∧ R.carrier ≤ B := by
  obtain ⟨W, hW, hWd⟩ := exists_disjoint_paths_of_sameEffectOn
    (fun x : X => x.val) L.finish (fun x => hX x.property)
    (fun x => hY (mem_range_self x)) (carrier_reaches_finish L) (carrier_separates_starts L) heff
  have make (x : X) := exists_simpleGraph_walk_of_le hM (W x)
  choose w hw hwB using make
  refine ⟨{ finish := L.finish, finish_mem := L.finish_mem, walk := w
            isPath := fun x => (Walk.isPath_def _).2 ((hw x).symm ▸ hW x)
            disjoint := fun x y h => by simpa only [hw] using hWd h }, rfl, ?_⟩
  exact iSup_le hwB

end Paper2.ExtGST
