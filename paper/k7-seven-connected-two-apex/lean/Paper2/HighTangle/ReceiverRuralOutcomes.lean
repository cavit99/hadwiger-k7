module

public import Paper2.HighTangle.ReceiverGluing
public import Paper2.HighTangle.DispersedApex
import Paper2.HighTangle.CleanDiscPlane
import Paper2.HighTangle.CleanDiscWallDrawing
import GraphMinor.GM11.Section4c

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface GraphMinor.GM09 Graph

variable {V S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S]

/-- Read an ordinary planar embedding from a simple graph drawn on the sphere. -/
theorem receiver_planar_of_spherical_drawing [Finite V] {G : SimpleGraph V}
    (hS : IsClosedSurface S) (sphere : IsSphere S)
    (D : GraphDrawing (Graph.ofSimpleGraph G) S) : Paper2.IsPlanar G := by
  obtain ⟨p, _, hp⟩ := GM11.exists_notMem_U (Γ := D.drawing) hS isOpen_univ univ_nonempty
  obtain ⟨j, hj, hr⟩ := exists_plane_chart_omitting sphere p
  have subset : D.drawing.U ⊆ range j := by
    rw [hr]
    intro z hz h
    exact hp ((mem_singleton_iff.1 h) ▸ hz)
  obtain ⟨d, _, _⟩ := (SurfaceGraphDrawing.ofGraphDrawing D).plane_embedding_in_chart
    j hj.isEmbedding subset
  exact ⟨d⟩

/-- Removing at most the three edges of a triangle cannot make an exact
receiver exterior rural in a host of minimum degree six. Gluing the
rural drawing back to the receiver would planarise the whole host after
the same edge deletions. -/
theorem receiver_excludes_rural_triangle_deletion [Finite V] {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) {G : SimpleGraph V} (hn : 3 ≤ Paper2.order V)
    (degree : MinDegree G 6) (hS : IsClosedSurface S) (sphere : IsSphere S)
    {K : Graph V (Sym2 V)} (E U : Society V (Sym2 V)) (inside : GraphDrawing K S)
    (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (hcoverV : V(K) ∪ V(E.G) = univ)
    (hcoverE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (hdis : Disjoint K.edgeSet E.G.edgeSet) (rim : V(K) ∩ V(E.G) = E.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hinside : inside.drawing.U ⊆ A) (hmeet : A ∩ B ⊆ discBd B)
    {ν : V → S} {φ : Circle ≃ₜ discBd B}
    (hν : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (agree : AgreesWithOArcHomeo ν E.Ω (discBd B) φ)
    (removed : Set (Sym2 V)) (hremoved : removed ⊆ E.G.edgeSet) (size : removed.ncard ≤ 3)
    (hU : U.G = E.G.deleteEdges removed) (hΩ : U.Ω = E.Ω) :
    ¬ U.IsRuralSociety := by
  intro rural
  obtain ⟨Ω₀, hΩ₀, _, rural⟩ := rural
  let N : Neighborhood V (Sym2 V) := ⟨U.G, U.Ω, Ω₀, U.finite_V, U.finite_E, U.bar_subset, hΩ₀⟩
  let H := Graph.ofSimpleGraph (G.deleteEdges removed)
  have keep : Disjoint K.edgeSet removed := hdis.mono_right hremoved
  have belowK : K ≤ H := by
    refine ⟨subset_univ _, fun e x y link => ?_⟩
    have linkG := hK.isLink_mono link
    change (Graph.ofSimpleGraph (G.deleteEdges removed)).IsLink e x y
    rw [Graph.ofSimpleGraph_isLink] at linkG ⊢
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨linkG.1, linkG.2, fun he => disjoint_left.1 keep link.edge_mem he⟩
  have belowN : N.G ≤ H := by
    refine ⟨subset_univ _, fun e x y link => ?_⟩
    change U.G.IsLink e x y at link
    rw [hU, Graph.deleteEdges_isLink] at link
    have linkG := hE.isLink_mono link.1
    change (Graph.ofSimpleGraph (G.deleteEdges removed)).IsLink e x y
    rw [Graph.ofSimpleGraph_isLink] at linkG ⊢
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨linkG.1, linkG.2, link.2⟩
  have coverV : V(K) ∪ V(N.G) = V(H) := by
    change V(K) ∪ V(U.G) = univ
    rw [hU]
    exact hcoverV
  have coverE : K.edgeSet ∪ N.G.edgeSet = H.edgeSet := by
    change K.edgeSet ∪ U.G.edgeSet = (G.deleteEdges removed).edgeSet
    rw [hU, Graph.edgeSet_deleteEdges, SimpleGraph.edgeSet_deleteEdges]
    change K.edgeSet ∪ (E.G.edgeSet \ removed) = (Graph.ofSimpleGraph G).edgeSet \ removed
    rw [← hcoverE]
    rw [union_sdiff_distrib, sdiff_eq_left.2 keep]
  have dis : Disjoint K.edgeSet N.G.edgeSet := by
    change Disjoint K.edgeSet U.G.edgeSet
    rw [hU]
    exact hdis.mono_right Graph.deleteEdges_le.edgeSet_mono
  have shared : V(K) ∩ V(N.G) = N.Ω.bar := by
    change V(K) ∩ V(U.G) = U.Ω.bar
    rw [hU, hΩ]
    exact rim
  obtain ⟨_, joint, _, _, _⟩ :=
    receiver_glue_rural_neighborhood inside (N := N) rural belowK belowN coverV coverE dis shared
      A hB hinside hmeet hν (hΩ.symm ▸ agree)
  have loss : edgeCount G ≤ edgeCount (G.deleteEdges removed) + 3 := by
    simp only [edgeCount, SimpleGraph.edgeSet_deleteEdges]
    exact (Set.ncard_le_ncard_sdiff_add_ncard G.edgeSet removed).trans (Nat.add_le_add_left size _)
  exact nonplanar_after_removing_three_edges ext hn degree loss
    (receiver_planar_of_spherical_drawing hS sphere joint)

end Paper2.HighTangle
