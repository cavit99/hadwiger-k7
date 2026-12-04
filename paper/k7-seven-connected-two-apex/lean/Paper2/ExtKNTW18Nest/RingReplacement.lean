module

public import Paper2.ExtKNTW18Nest.EarBoundary
public import Paper2.ExtKNTW18Nest.WeightedCut
import Paper2.ExtKNTW18Nest.BandSchedule
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section11b
import GraphMinor.GM16.ProperBridgeIntersections

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- In the band between a normal cut and a tight ring, a bridge of the
inside graph together with the ring can attach to at most one new ring
vertex. Old feet where the two boundaries meet remain unrestricted. -/
theorem annular_bridge_has_at_most_one_new_foot {G : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    {D R : Set EuclideanPlane} (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hn : IsNormal Γ D)
    {C H B : Graph V E} (hC : C ≤ H) (hH : V(H) = V(C) ∪ V(graphInDisc Γ D))
    (hB : GM14.IsBridge (graphInDisc Γ R) H B)
    (hconv : ∀ {P : Graph V E} {u v : V}, IsGraphPathWithEnds G P u v → u ≠ v →
      V(P) ∩ V(C) = {u, v} → Disjoint E(P) E(C) → graphDrawingSubgraphU Γ P ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ P) → False)
    {u v : V} (hu : u ∈ V(B) ∩ (V(C) \ V(graphInDisc Γ D)))
    (hv : v ∈ V(B) ∩ (V(C) \ V(graphInDisc Γ D))) : u = v := by
  by_contra huv
  obtain ⟨P, hP, hV⟩ := path_in_bridge hB
    ⟨hu.1, hC.vertexSet_mono hu.2.1⟩ ⟨hv.1, hC.vertexSet_mono hv.2.1⟩ huv
  have hPR := hP.le.trans hB.2.1
  have hPG := hPR.trans (graphInDisc_le Γ R)
  apply hconv (hP.mono (hB.2.1.trans (graphInDisc_le Γ R))) huv
  · ext w
    constructor
    · rintro ⟨hw, hwC⟩
      exact (hV hw).resolve_left (fun h => h.2 (hC.vertexSet_mono hwC))
    · rintro (rfl | rfl)
      · exact ⟨hP.left_mem, hu.2.1⟩
      · exact ⟨hP.right_mem, hv.2.1⟩
  · exact (GM16.isBridge_disjoint_edgeSet hB).mono hP.le.edgeSet_mono hC.edgeSet_mono
  · exact (graphDrawingSubgraphU_mono Γ hPR).trans (graphInDisc_drawing Γ hR.isCompact.isClosed)
  · apply disjoint_drawing_of_disjoint_inside_vertices Γ hD hn hPG
    refine Set.disjoint_left.mpr fun w hw hwI => ?_
    rcases hV hw with h | (rfl | rfl)
    · exact h.2 (hH ▸ Or.inr hwI)
    · exact hu.2.2 hwI
    · exact hv.2.2 hwI

private theorem weighted_cut_at_short_circuit (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    {i : Fin s} (hC : IsGraphCircuit N.G (C i)) (hR : IsClosedDisc (R i))
    (hbd : discBd (R i) = graphDrawingSubgraphU P.Γ (C i))
    (hRi : P.Δ₀ ⊆ R i) (hRo : R i ⊆ P.Δ) (hsize : V(C i).ncard ≤ 2 * d + 1) :
    ∃ W : WeightedCut S U P C R d, W.disc = R i := by
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo hR
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order P.Γ N.finite_V hR φ
  have hΩC : Ω.bar = V(C i) := by
    rw [hΩ]
    ext v
    constructor
    · rintro ⟨hv, hf⟩
      have hx := hf ((mem_vertexSet_iff P.Γ hv).mpr rfl)
      exact mem_vertexSet_of_vertexPt_mem P.Γ hC.1 hv (hbd ▸ frontier_eq_discBd_plane hR ▸ hx)
    · intro hv
      refine ⟨hC.1.vertexSet_mono hv, ?_⟩
      exact (frontier_eq_discBd_plane hR).symm ▸ hbd.symm ▸ graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv
  have hne : Ω.bar.Nonempty := by
    obtain ⟨e, he⟩ := hC.edgeSet_nonempty
    obtain ⟨a, b, hab⟩ := (C i).exists_isLink_of_mem_edgeSet he
    exact hΩC.symm ▸ ⟨a, hab.left_mem⟩
  let Empty : Fin 0 → Graph V E := Fin.elim0
  have hempty : N.IsNest P Empty :=
    ⟨fun i => i.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  have hn := normal_of_circuit_boundary P.Γ hC.1 hR hbd
  obtain ⟨T, O, hTO, hTΩ, hTV, hTE, _⟩ := nested_truncation_of_ordered_normal_disc
    hcomp P hinner hR hRi hRo hn hφ hΩ hag hempty (fun j => j.elim0)
  have hTG : T.G = coreInDisc S U P (R i) := by
    refine (Compatible.of_le_le hTO.1 (coreInDisc_le hcomp P _)).ext ?_ ?_
    · rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc]
      exact hTV
    · rw [coreInDisc, edgeSet_subgraphUnion hcomp.1.1.1 ((graphInDisc_le P.Γ _).trans hcomp.1.1.2.1),
        edgeSet_graphInDisc P.Γ hR.isCompact.isClosed]
      exact hTE
  have hdepth : T.HasLinearDecompositionOfDepthLE d := by
    apply T.theorem_8_1_proof (Or.inl (hTΩ.symm ▸ hne))
    intro F hF
    have h := twice_transaction_card_le_boundary hF
    rw [hTΩ, hΩC] at h
    omega
  obtain ⟨n | n, t, X, hX, hd⟩ := hdepth
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨j, _⟩ := hX.range_t ▸ hTΩ.symm ▸ hv
    exact Fin.elim0 j
  obtain ⟨a, b, hroot, hcover, hgap, hzero⟩ := arcs_of_linear_decomposition hX hd
  refine ⟨⟨R i, hR, hRi, hRo, hn, Ω, hΩ, φ, hφ, hag, n, t, hX.injective_t,
    hTΩ ▸ hX.range_t, hTΩ ▸ hX.clockwise_t, ⟨a, b⟩, hTG ▸ hcover, hroot, ?_⟩, rfl⟩
  intro j
  change {v ∈ V(coreInDisc S U P (R i)) | j ∈ arcGaps (a v) (b v)}.ncard ≤
    d + 2 * ringWeight P C R (R i) s(t j, t (j + 1))
  rw [← hTG]
  apply Nat.le_trans ?_ (Nat.le_add_right d _)
  by_cases hj : j = Fin.last n
  · rw [hj, hzero, ncard_empty]
    exact Nat.zero_le _
  · exact hgap (j.castPred hj)

/-- For a missing ring with at most twice the base depth plus one
vertices, the transaction bound supplies a replacement directly.
The score improves in the no-edge case, including when the two
boundaries are disjoint. -/
theorem improve_at_short_circuit_of_no_edge (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀) (hsimple : IsSimpleGraph N.G)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, IsGraphCircuit N.G (C j)) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (W : WeightedCut S U P C R d) {i : Fin s} (hRi : P.Δ₀ ⊆ R i)
    (hRo : R i ⊆ P.Δ) (hsize : V(C i).ncard ≤ 2 * d + 1)
    (hno : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i ∧
      toColex (fun j : Fin s => (ringBoundaryPairs P W.disc (R j) (C j)).ncard) <
        toColex (fun j : Fin s => (ringBoundaryPairs P W'.disc (R j) (C j)).ncard) := by
  obtain ⟨W', hW'⟩ := weighted_cut_at_short_circuit hcomp P hinner (hC i) (hR i) (hbd i) hRi hRo hsize
  obtain ⟨e, he⟩ := (hC i).edgeSet_nonempty
  obtain ⟨u, v, hlink⟩ := (C i).exists_isLink_of_mem_edgeSet he
  obtain ⟨x, hx⟩ := hinner.nonempty_discInt
  rw [← interior_eq_discInt_plane hinner] at hx
  refine ⟨W', hW', ?_⟩
  rw [hW']
  exact circuit_improves_score_of_no_edge P C R hC hR hbd hnest W.closedDisc W.normal
    ⟨x, interior_mono W.inner hx, interior_mono hRi hx⟩ hno
    (hsimple.ne_of_isLink (hlink.mono (hC i).1)) hlink

end Paper2.ExtKNTW18Nest
