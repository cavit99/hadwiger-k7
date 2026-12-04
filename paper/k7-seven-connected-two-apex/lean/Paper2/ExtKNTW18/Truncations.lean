module

public import Paper2.ExtKNTW18.Society
import Paper2.ExtLinkages.NestedSocieties
import Paper2.ExtLinkages.NestRestriction
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- A rural composition is a planar truncation in the paper interface. -/
theorem isPlanarTruncation_of_composition (h : S.IsComposition U N) (hr : N.IsRural) :
    IsPlanarTruncation S U N := by
  obtain ⟨⟨⟨hU, hN, hV, hE, _⟩, _⟩, hΩ, hΩ₀, hI⟩ := h
  refine ⟨hU, hN, (Compatible.of_le_le (subgraphUnion_le hU hN) le_rfl).ext ?_ ?_,
    hΩ, hΩ₀, hI.symm, hr⟩
  · rwa [vertexSet_subgraphUnion]
  · rwa [edgeSet_subgraphUnion hU hN]

/-- Assign shared edges to the neighbourhood, keeping its drawing and rings. -/
theorem IsPlanarTruncation.exists_composition (h : IsPlanarTruncation S U N) :
    ∃ U' : Society V E, S.IsComposition U' N ∧ U'.Ω = U.Ω ∧ U'.G ≤ U.G := by
  obtain ⟨hU, hN, hUnion, hΩ, hΩ₀, hI, _⟩ := h
  let U' := ExtLinkages.restrictSocietyEdges U E(N.G)ᶜ
  have hV := congrArg Graph.vertexSet hUnion
  rw [vertexSet_subgraphUnion] at hV
  have hE := congrArg Graph.edgeSet hUnion
  rw [edgeSet_subgraphUnion hU hN] at hE
  refine ⟨U', ⟨⟨⟨restrict_le.trans hU, hN, hV, ?_, ?_⟩, hΩ ▸ N.bar_subset⟩,
    hΩ, hΩ₀, hI.symm⟩, rfl, restrict_le⟩
  · change (E(U.G) \ E(N.G)) ∪ E(N.G) = E(S.G)
    rwa [sdiff_union_self]
  · exact disjoint_sdiff_left

theorem IsNestedSociety.exists_composition {s : ℕ} (h : IsNestedSociety S s) :
    ∃ U N, S.IsComposition U N ∧ N.IsRural ∧ N.HasBreadthGe s := by
  obtain ⟨U, N, ht, P, C, _, hn⟩ := h
  obtain ⟨U', hc, _, _⟩ := ht.exists_composition
  exact ⟨U', N, hc, ht.2.2.2.2.2.2, P, C, hn⟩

/-- The edgeless graph on the boundary gives a reflexive planar truncation
whenever the society has a rural outer neighbourhood. -/
theorem IsPlanarTruncation.refl (h : IsPlanarTruncation S U N) :
    ∃ N₀, IsPlanarTruncation S S N₀ := by
  obtain ⟨_, _, _, hΩ, _, _, hrural⟩ := h
  obtain ⟨Γ, Δ, _, hΔ, _, _, hb, _, ⟨φ, hφ, hag⟩, _⟩ := hrural
  let H := Graph.noEdge S.Ω.bar E
  have hH : H ≤ N.G := noEdge_le_iff.mpr (hΩ ▸ N.bar_subset)
  obtain ⟨Γ', hdraw, _, _, _, hv, _, _⟩ := GM09.GraphDrawing.ofSubgraph Γ hH
  let N₀ : Neighborhood V E := ⟨H, S.Ω, S.Ω, S.Ω.finite_bar, finite_empty,
    Subset.rfl, Subset.rfl⟩
  have hΩ' (v : V) (hV : v ∈ S.Ω.bar) : graphDrawingVertexSet Γ' v ⊆ subBd Δ := by
    have hVN : v ∈ V(N.G) := hH.vertexSet_mono hV
    rw [hv v hV]
    exact (hb v hVN).mpr (hΩ.symm ▸ hV)
  have hag' : DrawingAgreesWithOArcHomeo Γ' S.Ω (subBd Δ) φ := by
    refine ⟨hΩ', ?_⟩
    intro a b c hc
    have habc (x : V) (hx : x ∈ ([a, b, c] : List V)) : x ∈ V(H) := hc.2.1 x hx
    obtain ⟨x, y, z, hxy, hyz, hzx, ha, hb, hc⟩ := hag.2 a b c (hΩ.symm ▸ hc)
    exact ⟨x, y, z, hxy, hyz, hzx, (hv a (habc a (by simp))).symm ▸ ha,
      (hv b (habc b (by simp))).symm ▸ hb, (hv c (habc c (by simp))).symm ▸ hc⟩
  have hboundary : Γ'.drawing.U ⊆ subBd Δ := by
    rw [hdraw]
    rintro x (hx | hx)
    · obtain ⟨v, hvH, hxp⟩ := mem_iUnion₂.mp hx
      exact (hb v (hH.vertexSet_mono hvH)).mpr (hΩ.symm ▸ hvH) hxp
    · obtain ⟨e, he, _⟩ := mem_iUnion₂.mp hx
      exact he.elim
  have hb' (v : V) (hvH : v ∈ V(H)) :
      graphDrawingVertexSet Γ' v ⊆ subBd Δ ↔ v ∈ S.Ω.bar := iff_of_true (hΩ' v hvH) hvH
  have hr : N₀.IsRural := by
    refine ⟨Γ', Δ, Δ, hΔ, Subset.rfl, ?_, hb', hb', ⟨φ, hφ, hag'⟩,
      Or.inr ⟨hΔ, φ, hφ, hag'⟩⟩
    rw [interior_eq_discInt_plane hΔ]
    intro x hx
    have hx' := hboundary hx
    exact ⟨GM09.subBd_subset_of_isClosed hΔ.isCompact.isClosed hx', fun hi => hi.2 ((subBd_eq_discBd_plane hΔ) ▸ hx')⟩
  refine ⟨N₀, isPlanarTruncation_of_composition ?_ hr⟩
  refine ⟨⟨⟨le_rfl, noEdge_le_iff.mpr S.bar_subset, union_eq_left.mpr S.bar_subset, ?_, ?_⟩,
    Subset.rfl⟩, rfl, rfl, (inter_eq_right.mpr S.bar_subset).symm⟩
  · exact union_empty _
  · exact disjoint_empty _

theorem IsNestedSociety.refl_truncation {s : ℕ} (h : IsNestedSociety S s) :
    ∃ N, IsPlanarTruncation S S N := by
  obtain ⟨_, _, ht, _⟩ := h
  exact ht.refl

end Paper2.ExtKNTW18
