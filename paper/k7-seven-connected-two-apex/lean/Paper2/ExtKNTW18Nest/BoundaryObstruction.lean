module

public import Paper2.ExtKNTW18Nest.TightNest
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.Section6b
import GraphMinor.GM09.Section8

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private theorem composition_of_boundary_extension (hG : U.G = S.G)
    (hres : U.Ω.IsRestriction S.Ω.bar S.Ω) :
    ∃ O, S.IsComposition U O ∧ O.IsRural := by
  have hbar := hres.bar_subset
  let G₀ := Graph.noEdge U.Ω.bar E
  have hle : G₀ ≤ S.G := noEdge_le_iff.mpr (hG ▸ U.bar_subset)
  let O₀ : Neighborhood V E :=
    ⟨G₀, U.Ω, U.Ω, U.Ω.finite_bar, finite_empty, Subset.rfl, Subset.rfl⟩
  let O : Neighborhood V E := {O₀ with Ω := S.Ω, bar_subset := hbar}
  obtain ⟨Γ, φ, hφ, hU, hag⟩ := exists_edgeless_presentation U.Ω
    (G := G₀) (vertexSet_noEdge _ _) (edgeSet_noEdge _ _)
  have hD : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl _⟩
  have hr : O₀.IsRural := by
    refine ⟨Γ, ClosedUnitDisc, ClosedUnitDisc, hD, Subset.rfl, ?_, ?_, ?_,
      ⟨φ, hφ, hag⟩, Or.inr ⟨hD, φ, hφ, hag⟩⟩
    · rw [interior_eq_discInt_plane hD, discInt, ← subBd_eq_discBd_plane hD]
      exact hU.trans (fun z hz => ⟨subBd_subset_of_isClosed hD.isCompact.isClosed hz,
        fun hi => hi.2 hz⟩)
    · exact fun v hv => iff_of_true (hag.1 v hv) hv
    · exact fun v hv => iff_of_true (hag.1 v hv) hv
  refine ⟨O, ⟨⟨⟨hG ▸ le_rfl, hle, ?_, ?_, disjoint_empty _⟩, hbar⟩, rfl, rfl, ?_⟩,
    hr.restrict_outer rfl rfl hbar (fun _ _ _ hc => (hres.isClockwise3_iff.mp hc).2.2.2)⟩
  · exact union_eq_left.mpr U.bar_subset |>.trans (congrArg Graph.vertexSet hG)
  · exact (union_empty _).trans (congrArg Graph.edgeSet hG)
  · exact (inter_eq_right.mpr U.bar_subset).symm

/-- An extra foot inside a drawn circuit can obstruct realising a given
truncation as a cut of the fixed nest drawing. The truncation here keeps the
whole graph, with a rural edgeless exterior and one additional boundary foot.
The obstruction concerns that specified truncation and drawing. -/
theorem exists_depth79_truncation_with_interior_foot (hconn : S.IsKConnected 6)
    (hS : ¬ S.IsRuralSociety) (hsize : S.Ω.bar.ncard ≤ 158)
    {a b : V} (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hab : a ≠ b)
    (hgap : S.Ω.interval a b = ∅) {T : Society V E}
    (htr : IsPlanarTruncation S T N) (P : Presentation N) {s : ℕ} (hs : 2 ≤ s)
    {C : Fin s → Graph V E} (hC : N.IsNest P C) :
    ∃ U O, IsPlanarTruncation S U O ∧ U.G = S.G ∧
      U.HasLinearDecompositionOfDepthLE 79 ∧ ¬ U.IsRuralSociety ∧
      ¬ ∃ D : Set EuclideanPlane, IsClosedDisc D ∧ P.Γ.drawing.U ⊆ D ∧
        ∀ v ∈ U.Ω.bar ∩ V(N.G), graphDrawingVertexSet P.Γ v ⊆ frontier D := by
  obtain ⟨J, D, hJ, hD, horder, _⟩ := exists_tight_nest P hC
  let i : Fin s := ⟨0, by omega⟩
  let j : Fin s := ⟨1, by omega⟩
  obtain ⟨e, he⟩ := (hJ i).1.edgeSet_nonempty
  obtain ⟨v, _, hv⟩ := (J i).exists_isLink_of_mem_edgeSet he
  have hvN : v ∈ V(N.G) := (hJ i).1.1.vertexSet_mono hv.left_mem
  let x := vertexPt P.Γ v
  have hxJ : x ∈ graphDrawingSubgraphU P.Γ (J i) :=
    vertexPt_mem_subgraphU P.Γ hv.left_mem (hJ i).1.1
  have hij : i < j := by change 0 < 1; omega
  have hx : x ∈ interior (D j) := horder i j hij (discBd_subset _ ((hJ i).2.2 ▸ hxJ))
  have hvertex : x ∈ graphDrawingVertexSet P.Γ v := (mem_vertexSet_iff P.Γ hvN).mpr rfl
  have hvbar : v ∉ S.Ω.bar := by
    intro h
    have hbd := (P.mem_bd_Δ_iff v hvN).mpr (htr.2.2.2.1.symm ▸ h) hvertex
    have hint := interior_mono (hD j).2 hx
    rw [subBd_eq_discBd_plane P.isClosedDisc_Δ] at hbd
    rw [interior_eq_discInt_plane P.isClosedDisc_Δ] at hint
    exact hint.2 hbd
  obtain ⟨U, hG, hbar, hres, _⟩ := S.exists_extension ha hb hab
    (htr.2.1.vertexSet_mono hvN) hvbar hgap
  obtain ⟨O, hcomp, hR⟩ := composition_of_boundary_extension hG hres
  have hU : ¬ U.IsRuralSociety := fun h => hS (Paper2.ExtLinkages.rural_of_rural_core
    (fun k hk => hconn k (by omega)) hcomp hR h)
  have hcard : U.Ω.bar.ncard ≤ 159 := by
    rw [hbar]
    exact (ncard_union_le _ _).trans (by rw [ncard_singleton]; omega)
  have hdepth : U.HasLinearDecompositionOfDepthLE 79 := by
    apply U.theorem_8_1_proof (Or.inl ⟨v, hbar ▸ Or.inr rfl⟩)
    intro F hF
    have := twice_transaction_card_le_boundary hF
    omega
  refine ⟨U, O, isPlanarTruncation_of_composition hcomp hR, hG, hdepth, hU, ?_⟩
  rintro ⟨B, hB, hcover, hfeet⟩
  have hDsub : D j ⊆ B := subset_of_discBd_subset hB (hJ j).2.1
    ((hJ j).2.2 ▸ (graphDrawingSubgraphU_subset_U P.Γ (J j)).trans hcover)
  have hxB := interior_mono hDsub hx
  have hxfront := hfeet v ⟨hbar ▸ Or.inr rfl, hvN⟩ hvertex
  rw [hB.isCompact.isClosed.frontier_eq] at hxfront
  exact hxfront.2 hxB

end Paper2.ExtKNTW18Nest
