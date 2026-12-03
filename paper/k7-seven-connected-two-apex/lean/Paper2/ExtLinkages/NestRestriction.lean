module

public import Paper2.ExtLinkages.NestCut
public import Paper2.ExtLinkages.LinkageSuppression
import GraphMinor.GM09.Section10g
import GraphMinor.GM10.Section7TreeWidth
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Restrict the edges of a nested society and of both sides of its
composition by the same set. The two vertex boundaries and every retained
ring keep their original drawings. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set SimpleGraph GraphMinor GraphMinor.GM05 GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

/-- Restrict the edges of a society, keeping its boundary and vertices. -/
def restrictSocietyEdges {V E : Type} (S : Society V E) (A : Set E) : Society V E :=
  { S with
    G := S.G.restrict A
    finite_E := S.finite_E.subset restrict_le.edgeSet_mono }

private def restrictNeighborhoodEdges {V E : Type} (N : Neighborhood V E) (A : Set E) :
    Neighborhood V E :=
  { N with
    G := N.G.restrict A
    finite_E := N.finite_E.subset restrict_le.edgeSet_mono }

private theorem le_restrict_of_edgeSet {V E : Type} {G H : Graph V E} {A : Set E}
    (hle : H ≤ G) (hA : E(H) ⊆ A) : H ≤ G.restrict A :=
  ⟨hle.vertexSet_mono, fun _ _ _ h => ⟨hA h.edge_mem, h.mono hle⟩⟩

/-- Keeping all edges of the chosen rings is enough to keep the full
nest of a composition after restricting its edge set. -/
theorem restrict_edges_retains_nest {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N) {D : Presentation N}
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest D C) (A : Set E)
    (hkeep : ∀ i, E(C i) ⊆ A) :
    ∃ (N' : Neighborhood V E) (D' : Presentation N'),
      (restrictSocietyEdges S A).IsComposition (restrictSocietyEdges S₀ A) N' ∧
      N'.G = N.G.restrict A ∧ N'.Ω = N.Ω ∧ N'.Ω₀ = N.Ω₀ ∧
      N'.IsNest D' C ∧
      ∀ R ≤ N'.G, graphDrawingSubgraphU D'.Γ R = graphDrawingSubgraphU D.Γ R := by
  let N' := restrictNeighborhoodEdges N A
  have hN' : N'.G ≤ N.G := restrict_le
  obtain ⟨D', hΔ, hΔ₀, _, hdraw⟩ := D.exists_of_le (N' := N') hN'
    D.isClosedDisc_Δ D.Δ₀_subset_Δ ((graphDrawingSubgraphU_subset_U D.Γ _).trans D.U_subset)
    (fun v hv => D.mem_bd_Δ_iff v hv) (fun v hv => D.mem_bd_Δ₀_iff v hv)
    D.agrees_Δ D.agrees_Δ₀
  have hle {G H : Graph V E} (h : H ≤ G) : H.restrict A ≤ G.restrict A :=
    le_restrict_of_edgeSet (restrict_le.trans h) (by rw [edgeSet_restrict]; exact inter_subset_right)
  have hsep := hcomp.1.1
  have hcomp' : (restrictSocietyEdges S A).IsComposition (restrictSocietyEdges S₀ A) N' := by
    refine ⟨⟨⟨hle hsep.1, hle hsep.2.1, hsep.2.2.1, ?_, ?_⟩, hcomp.1.2⟩,
      hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2⟩
    · change (E(S₀.G) ∩ A) ∪ (E(N.G) ∩ A) = E(S.G) ∩ A
      rw [← union_inter_distrib_right, hsep.2.2.2.1]
    · exact hsep.2.2.2.2.mono inter_subset_left inter_subset_left
  obtain ⟨hc, hd, K, hK, hsub, hmono⟩ := hC
  have hCN (i) : C i ≤ N'.G := le_restrict_of_edgeSet (hc i).1 (hkeep i)
  refine ⟨N', D', hcomp', rfl, rfl, rfl, ⟨fun i => ⟨hCN i, (hc i).2⟩, hd, K,
    fun i => ⟨(hK i).1, (hK i).2.trans (hdraw _ (hCN i)).symm⟩, ?_, hmono⟩, hdraw⟩
  intro i
  rw [hΔ, hΔ₀]
  exact hsub i

private def simple_walk_of_labelled {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)}
    (hle : H ≤ Graph.ofSimpleGraph G) {u v : V} : GraphWalk H u v → G.Walk u v
  | .nil _ => .nil
  | .cons hl W => .cons (by
      have he := hl.mono hle
      rw [Graph.ofSimpleGraph_isLink] at he
      obtain ⟨rfl, ha⟩ := he
      exact ha) (simple_walk_of_labelled hle W)

private theorem simple_walk_of_labelled_lists {V : Type} {G : SimpleGraph V}
    {H : Graph V (Sym2 V)} (hle : H ≤ Graph.ofSimpleGraph G) {u v : V} (W : GraphWalk H u v) :
    (simple_walk_of_labelled hle W).support = W.support ∧
      (simple_walk_of_labelled hle W).edges = W.edges := by
  induction W with
  | nil => exact ⟨rfl, rfl⟩
  | cons hl W ih =>
    have he := hl.mono hle
    rw [Graph.ofSimpleGraph_isLink] at he
    obtain ⟨rfl, _⟩ := he
    simp only [simple_walk_of_labelled, Walk.support_cons, Walk.edges_cons, GraphWalk.support_cons,
      GraphWalk.edges_cons, ih.1, ih.2, and_self]

/-- Convert disjoint labelled paths to a paired linkage on the edge set
of the same simple society. -/
theorem paired_linkage_of_graph_paths_support {V : Type} {G : SimpleGraph V}
    {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {r : ℕ} {a b : Fin r → V} {P : Fin r → Graph V (Sym2 V)}
    (hP : ∀ i, IsGraphPathWithEnds H (P i) (a i) (b i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    ∃ Q : PairedLinkage (fromEdgeSet E(H)) a b,
      ∀ i, {z | z ∈ (Q.walk i).support} = V(P i) := by
  classical
  have hh : H ≤ Graph.ofSimpleGraph (fromEdgeSet E(H)) := by
    refine ⟨subset_univ _, ?_⟩
    intro e x y he
    have h := he.mono hH
    rw [Graph.ofSimpleGraph_isLink] at h ⊢
    obtain ⟨rfl, hx⟩ := h
    exact ⟨rfl, he.edge_mem, hx.ne⟩
  have hW i := (hP i).2
  choose W hs hV _ using hW
  let L (i : Fin r) := simple_walk_of_labelled ((hP i).le.trans hh) (W i)
  have hhL (i) : {z | z ∈ (L i).support} = V(P i) := by
    rw [(simple_walk_of_labelled_lists ((hP i).le.trans hh) (W i)).1, ← hV i]
  refine ⟨{ walk := L, isPath := ?_, disjoint := ?_ }, hhL⟩
  · intro i
    exact Walk.IsPath.mk' ((simple_walk_of_labelled_lists ((hP i).le.trans hh) (W i)).1.symm ▸ hs i)
  · intro i j hij
    rw [hhL i, hhL j]
    exact hd hij

/-- Convert disjoint labelled paths to a linkage on the same edges. -/
theorem paired_linkage_of_graph_paths {V : Type} {G : SimpleGraph V}
    {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {r : ℕ} {a b : Fin r → V} {P : Fin r → Graph V (Sym2 V)}
    (hP : ∀ i, IsGraphPathWithEnds H (P i) (a i) (b i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    Nonempty (PairedLinkage (fromEdgeSet E(H)) a b) := by
  obtain ⟨Q, _⟩ := paired_linkage_of_graph_paths_support hH hP hd
  exact ⟨Q⟩

private theorem degree_of_ring_union {V : Type} [Finite V] {G : SimpleGraph V}
    {N : Neighborhood V (Sym2 V)} {D : Presentation N} (hN : N.G ≤ Graph.ofSimpleGraph G)
    {s : ℕ} {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C) (x : V) :
    ((fromEdgeSet (⋃ i, E(C i))).neighborSet x).ncard ≤ 2 := by
  classical
  let L := fromEdgeSet (⋃ i, E(C i))
  by_cases hx : (L.neighborSet x).Nonempty
  · have hlink (z : V) (hz : z ∈ L.neighborSet x) : ∃ i, (C i).IsLink s(x, z) x z := by
      have hz' : s(x, z) ∈ ⋃ i, E(C i) ∧ x ≠ z := hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz'.1
      obtain ⟨u, v, huv⟩ := (C i).exists_isLink_of_mem_edgeSet hi
      have h := huv.mono ((hC.1 i).1.trans hN)
      rw [Graph.ofSimpleGraph_isLink] at h
      rcases Sym2.eq_iff.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, huv⟩
      · exact ⟨i, huv.symm⟩
    obtain ⟨y, hy⟩ := hx
    obtain ⟨i, hxy⟩ := hlink y hy
    obtain ⟨hCi, u, W, hW, hpos, hCW, hCE⟩ := hC.1 i
    let P := simple_walk_of_labelled (hCi.trans hN) W
    obtain ⟨hps, hpe⟩ := simple_walk_of_labelled_lists (hCi.trans hN) W
    change P.support = W.support at hps
    change P.edges = W.edges at hpe
    have hp : P.IsCycle := by
      refine (Walk.isCycle_def P).mpr ⟨⟨hpe.symm ▸ hW.2⟩, ?_, hps.symm ▸ hW.1⟩
      intro he
      change 0 < W.edges.length at hpos
      rw [← hpe, he] at hpos
      exact (Nat.lt_irrefl 0) hpos
    have hxP : x ∈ P.support := by
      rw [hps]
      change x ∈ {v | v ∈ W.support}
      rw [← hCW]
      exact hxy.left_mem
    rw [← hp.ncard_neighborSet_toSubgraph_eq_two hxP]
    refine ncard_le_ncard ?_ (toFinite _)
    intro z hz
    obtain ⟨j, hj⟩ := hlink z hz
    have hij : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (hC.2.1 h) hxy.left_mem hj.left_mem
    subst j
    apply Walk.adj_toSubgraph_iff_mem_edges.mpr
    rw [hpe]
    change s(x, z) ∈ {e | e ∈ W.edges}
    rw [← hCE]
    exact hj.edge_mem
  · rw [not_nonempty_iff_eq_empty.mp hx, ncard_empty]
    exact Nat.zero_le _

private theorem treewidth_of_spanning_subgraph {V : Type} [Finite V]
    (J : (⊤ : SimpleGraph V).Subgraph) (hspan : J.verts = univ)
    {w : ℕ} (hw : TreeWidthLE J w) : GM10.treeWidthPlusOne (asHypergraph J.spanningCoe) ≤ w + 1 := by
  obtain ⟨I, hI, T, χ, hD, hχ⟩ := hw
  let _ : Fintype I := hI
  let _ : Nonempty I := hD.isTree.connected.nonempty
  let K := asHypergraph J.spanningCoe
  have hcover : ⋃ i, χ i = K.vertexSet := hD.iUnion_eq.trans hspan
  have hedge : ∀ e ∈ K.edgeSet, ∃ i, K.ends e ⊆ χ i := by
    intro e he
    obtain ⟨x, y⟩ := e
    have hxy : J.Adj x y := he
    obtain ⟨i, hx, hy⟩ := hD.adj_mem hxy
    refine ⟨i, ?_⟩
    intro z hz
    change (Graph.ofSimpleGraph J.spanningCoe).Inc s(x, y) z at hz
    have hl : (Graph.ofSimpleGraph J.spanningCoe).IsLink s(x, y) x y := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, hxy⟩
    rcases hz.eq_or_eq_of_isLink hl with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨τ, hτ, hV⟩ := GM10.exists_treeDecomposition_of_vertex_bags K T χ hD.isTree hcover
    hedge (fun _ _ _ hp => hD.inter_subset hp)
  apply (GM10.treeWidthPlusOne_le_of_isTreeDecomposition hτ).trans
  exact GM10.treeDecompWidthPlusOne_le_iff.mpr (fun i => hV i ▸ hχ i)

/-- Reduce the width of a presented nested society carrying a pinned
linkage and fixed arms. The output uses the same cycles and the same
boundary orders in the original drawing. -/
theorem bounded_width_nested_linkage_reduction (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {k l t : ℕ} {a b : Fin k → V}
      {G : SimpleGraph V} {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
      {D : Presentation N} {s : ℕ} {C : Fin s → Graph V (Sym2 V)},
      S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.IsNest D C →
      ∀ (F : (⊤ : SimpleGraph V).Subgraph) (pins : Fin l ↪ V),
        F.spanningCoe ≤ fromEdgeSet E(S.G) →
        F.verts.ncard ≤ t → k + l ≤ K →
        (∃ P : PairedLinkage (fromEdgeSet E(S.G)) a b, Disjoint P.support (range pins)) →
        ∃ (J : (⊤ : SimpleGraph V).Subgraph)
          (N' : Neighborhood V (Sym2 V)) (D' : Presentation N'),
          (restrictSocietyEdges S J.edgeSet).IsComposition
            (restrictSocietyEdges S₀ J.edgeSet) N' ∧ N'.IsNest D' C ∧
          (restrictSocietyEdges S J.edgeSet).G ≤ Graph.ofSimpleGraph J.spanningCoe ∧
          J.spanningCoe ≤ fromEdgeSet E(S.G) ∧ J.spanningCoe ≤ G ∧ N'.G ≤ N.G ∧
          N'.Ω = N.Ω ∧ N'.Ω₀ = N.Ω₀ ∧
          F ≤ J ∧ GM10.treeWidthPlusOne (asHypergraph J.spanningCoe) ≤ w + t + 1 ∧
          ∃ Q : PairedLinkage J.spanningCoe a b, Disjoint Q.support (range pins) := by
  obtain ⟨w, hw⟩ := bounded_width_linkage_with_fixed_arms K
  refine ⟨w, ?_⟩
  intro V _ k l t a b G S S₀ N D s C hSG hcomp hC F pins hF ht hk ⟨P, hP⟩
  let B := SimpleGraph.toSubgraph (fromEdgeSet (⋃ i, E(C i))) (le_top : _ ≤ (⊤ : SimpleGraph V))
  let H := SimpleGraph.toSubgraph (fromEdgeSet E(S.G)) (le_top : _ ≤ (⊤ : SimpleGraph V))
  have hN := hcomp.1.1.2.1
  have hBH : B ≤ H := by
    refine ⟨subset_univ _, ?_⟩
    intro x y h
    obtain ⟨he, hne⟩ : s(x, y) ∈ ⋃ i, E(C i) ∧ x ≠ y := h
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    exact ⟨((hC.1 i).1.trans hN).edgeSet_mono hi, hne⟩
  have hr (i : Fin s) : E(C i) ⊆ B.edgeSet := by
    intro e he
    obtain ⟨x, y, hxy⟩ := (C i).exists_isLink_of_mem_edgeSet he
    have h := hxy.mono ((hC.1 i).1.trans (hN.trans hSG))
    rw [Graph.ofSimpleGraph_isLink] at h
    obtain ⟨rfl, ha⟩ := h
    exact B.mem_edgeSet.mpr ⟨mem_iUnion.mpr ⟨i, he⟩, ha.ne⟩
  have hFH : F ≤ H := ⟨subset_univ _, hF⟩
  obtain ⟨J, hBJ, hFJ, hJH, hwidth, Q, hQ⟩ :=
    hw B F H pins P hk hBH (degree_of_ring_union (hN.trans hSG) hC) hFH ht (subset_univ _) hP
  obtain ⟨N', D', hc, hN', hΩ, hΩ₀, hn, _⟩ := restrict_edges_retains_nest hcomp hC J.edgeSet
    (fun i => (hr i).trans (Subgraph.edgeSet_mono hBJ))
  have hJ : J.spanningCoe ≤ G := by
    intro x y hxy
    have hxy' : s(x, y) ∈ E(S.G) ∧ x ≠ y := hJH.2 hxy
    have he := hxy'.1
    obtain ⟨u, v, hl⟩ := S.G.exists_isLink_of_mem_edgeSet he
    have h := hl.mono hSG
    rw [Graph.ofSimpleGraph_isLink] at h
    exact h.2
  have hs : (restrictSocietyEdges S J.edgeSet).G ≤ Graph.ofSimpleGraph J.spanningCoe := by
    refine ⟨subset_univ _, ?_⟩
    intro e x y h
    have hl := h.2.mono hSG
    rw [Graph.ofSimpleGraph_isLink] at hl ⊢
    exact ⟨hl.1, J.edgeSet_spanningCoe.symm ▸ h.1⟩
  have hJV : J.verts = univ := eq_univ_of_univ_subset hBJ.1
  exact ⟨J, N', D', hc, hn, hs, hJH.2, hJ, hN'.symm ▸ restrict_le, hΩ, hΩ₀, hFJ,
    treewidth_of_spanning_subgraph J hJV hwidth, Q, hQ⟩

end Paper2.ExtLinkages
