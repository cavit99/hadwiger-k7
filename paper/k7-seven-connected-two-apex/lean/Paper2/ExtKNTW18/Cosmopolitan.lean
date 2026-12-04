module

public import Paper2.ExtKNTW18.Truncations
import Paper2.ExtKNTW18.RuralGluing
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.DiscDrawing

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S U W : Society V E} {O I : Neighborhood V E}

/-- The boundary degree count is at least the cosmopolitan bound. -/
theorem IsCosmopolitan.boundary_degree_count {k : ℕ} (h : IsCosmopolitan S k) :
    k ≤ {v ∈ S.Ω.bar | 2 ≤ {w | S.G.Adj v w}.ncard}.ncard := by
  obtain ⟨N, hN⟩ := exists_reflexive_planarTruncation S
  exact h S N hN

/-- Assign shared edges to the truncation, preserving its graph and degree counts. -/
theorem IsPlanarTruncation.exists_composition_with_same_core (h : IsPlanarTruncation S U O) :
    ∃ O', S.IsComposition U O' ∧ O'.IsRural := by
  obtain ⟨hU, hO, hUnion, hΩ, hΩ₀, hI, hr⟩ := h
  let O' : Neighborhood V E := {O with
    G := O.G.deleteEdges E(U.G)
    finite_E := O.finite_E.subset (deleteEdges_le (G := O.G)).edgeSet_mono}
  have hO' : O'.G ≤ S.G := deleteEdges_le.trans hO
  have hV := congrArg Graph.vertexSet hUnion
  rw [vertexSet_subgraphUnion] at hV
  have hE := congrArg Graph.edgeSet hUnion
  rw [edgeSet_subgraphUnion hU hO] at hE
  refine ⟨O', ⟨⟨⟨hU, hO', hV, ?_, disjoint_sdiff_right⟩, hΩ ▸ O.bar_subset⟩,
    hΩ, hΩ₀, hI.symm⟩, ?_⟩
  · change E(U.G) ∪ (E(O.G) \ E(U.G)) = E(S.G)
    rwa [union_sdiff_self]
  · exact hr.ofSubgraph (N' := O') deleteEdges_le
      (inter_eq_left.mpr O.bar_subset).symm (fun _ _ _ h => h)
      (inter_eq_left.mpr O.bar₀_subset).symm (fun _ _ _ h => h)

/-- Successive planar truncations with nonempty intermediate boundary
compose to a planar truncation of the original society. -/
theorem IsPlanarTruncation.trans (h₁ : IsPlanarTruncation S U O)
    (h₂ : IsPlanarTruncation U W I) (hne : U.Ω.bar.Nonempty) :
    ∃ N, IsPlanarTruncation S W N := by
  obtain ⟨O', hc₁, hr₁⟩ := h₁.exists_composition_with_same_core
  obtain ⟨I', hc₂, hr₂⟩ := h₂.exists_composition_with_same_core
  have hs₁ := hc₁.1.1
  have hs₂ := hc₂.1.1
  have hI := hs₂.2.1.trans hs₁.1
  have hW := hs₂.1.trans hs₁.1
  let G := subgraphUnion S.G O'.G I'.G
  have hG : G ≤ S.G := subgraphUnion_le hs₁.2.1 hI
  have hO' : O'.G ≤ G := le_subgraphUnion_left hs₁.2.1 hI
  have hI' : I'.G ≤ G := le_subgraphUnion_right hs₁.2.1 hI
  let N : Neighborhood V E := ⟨G, O'.Ω, I'.Ω₀, S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono, O'.bar_subset.trans hO'.vertexSet_mono,
    I'.bar₀_subset.trans hI'.vertexSet_mono⟩
  have hs : IsGraphSeparation N.G O'.G I'.G :=
    ⟨hO', hI', rfl, (edgeSet_subgraphUnion hs₁.2.1 hI).symm,
      hs₁.2.2.2.2.symm.mono_right hs₂.2.1.edgeSet_mono⟩
  have hΩ : O'.Ω₀ = I'.Ω := hc₁.2.2.1.trans hc₂.2.1.symm
  have hmeet : V(O'.G) ∩ V(I'.G) = I'.Ω.bar := by
    rw [hc₂.2.1]
    refine subset_antisymm ?_ (subset_inter (hc₁.2.2.1 ▸ O'.bar₀_subset) hc₂.1.2)
    intro v hv
    exact hc₁.2.2.2.symm ▸ ⟨hs₂.2.1.vertexSet_mono hv.2, hv.1⟩
  have hr : N.IsRural := rural_neighborhood_union hr₁ hr₂ hs rfl rfl hΩ hmeet (hc₂.2.1.symm ▸ hne)
  refine ⟨N, isPlanarTruncation_of_composition ?_ hr⟩
  refine ⟨⟨⟨hW, hG, ?_, ?_, ?_⟩, ?_⟩, hc₁.2.1, hc₂.2.2.1, ?_⟩
  · change V(W.G) ∪ (V(O'.G) ∪ V(I'.G)) = V(S.G)
    rw [union_left_comm, hs₂.2.2.1, union_comm, hs₁.2.2.1]
  · change E(W.G) ∪ E(G) = E(S.G)
    rw [edgeSet_subgraphUnion hs₁.2.1 hI, union_left_comm, hs₂.2.2.2.1,
      union_comm, hs₁.2.2.2.1]
  · change Disjoint E(W.G) E(G)
    rw [edgeSet_subgraphUnion hs₁.2.1 hI, disjoint_union_right]
    exact ⟨hs₁.2.2.2.2.mono_left hs₂.1.edgeSet_mono, hs₂.2.2.2.2⟩
  · exact (hc₁.2.1 ▸ O'.bar_subset).trans hO'.vertexSet_mono
  · change W.Ω.bar = V(W.G) ∩ (V(O'.G) ∪ V(I'.G))
    rw [hc₂.2.2.2, inter_union_distrib_left]
    symm
    apply union_eq_right.mpr
    rintro v ⟨hv, ho⟩
    exact ⟨hv, hc₂.1.2 (hc₁.2.2.2.symm ▸ ⟨hs₂.1.vertexSet_mono hv, ho⟩)⟩

/-- Positive cosmopolitan bounds are inherited by planar truncations. -/
theorem IsCosmopolitan.truncation {k : ℕ} (h : IsCosmopolitan S k) (hk : 1 ≤ k)
    (htr : IsPlanarTruncation S U O) : IsCosmopolitan U k := by
  intro W I hWI
  have hh := h U O htr
  have hne : U.Ω.bar.Nonempty := by
    have hi : {v ∈ U.Ω.bar | 2 ≤ {w | U.G.Adj v w}.ncard}.Nonempty := by
      by_contra! he
      rw [he, ncard_empty] at hh
      omega
    obtain ⟨v, hv, _⟩ := hi
    exact ⟨v, hv⟩
  obtain ⟨N, hn⟩ := htr.trans hWI hne
  exact h W N hn

/-- A planar truncation inherits the society connectivity. -/
theorem IsPlanarTruncation.connected {k : ℕ} (h : IsPlanarTruncation S U O)
    (hc : S.IsKConnected k) : U.IsKConnected k := by
  obtain ⟨_, hcomp, _⟩ := h.exists_composition_with_same_core
  exact ExtLinkages.connected_core_of_composition hc hcomp

end Paper2.ExtKNTW18
