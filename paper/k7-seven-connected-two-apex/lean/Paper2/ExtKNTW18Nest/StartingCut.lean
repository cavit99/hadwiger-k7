module

public import Paper2.ExtKNTW18Nest.TightNest
public import Paper2.ExtKNTW18Nest.WeightedCut
import Paper2.ExtKNTW18Nest.EarBoundary
import GraphMinor.GM09.Section8

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U T : Society V E} {N : Neighborhood V E}

/-- A normal disc whose core is a subgraph of a bounded-depth society
with the same clockwise boundary inherits its occurrence arcs. -/
theorem WeightedCut.exists_of_bounded_cut {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane} {D : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hinner : P.Δ₀ ⊆ D) (houter : D ⊆ P.Δ)
    (hnormal : IsNormal P.Γ D) (hG : coreInDisc S U P D ≤ T.G)
    (hboundary : T.Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D})
    {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (hag : DrawingAgreesWithOArcHomeo P.Γ T.Ω (subBd D) φ)
    (hne : T.Ω.bar.Nonempty) (hd : T.HasLinearDecompositionOfDepthLE d) :
    ∃ W : WeightedCut S U P C R d, W.disc = D ∧ W.Ω = T.Ω := by
  obtain ⟨n | n, t, X, hX, hdepth⟩ := hd
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨i, _⟩ := hX.range_t ▸ hv
    exact Fin.elim0 i
  obtain ⟨a, b, hr, hedge, hgap, hlast⟩ := arcs_of_linear_decomposition hX hdepth
  refine ⟨⟨D, hD, hinner, houter, hnormal, T.Ω, hboundary, φ, hφ, hag,
    n, t, hX.injective_t, hX.range_t, hX.clockwise_t, ⟨a, b⟩, ?_, hr, ?_⟩,
    rfl, rfl⟩
  · intro e he
    obtain ⟨i, hi⟩ := hedge e (hG.edgeSet_mono he)
    exact ⟨i, fun v hv => hi v (hv.mono hG)⟩
  · intro i
    have hsub : {v ∈ V(coreInDisc S U P D) | i ∈ arcGaps (a v) (b v)} ⊆
        {v ∈ V(T.G) | i ∈ arcGaps (a v) (b v)} := fun _ hv => ⟨hG.vertexSet_mono hv.1, hv.2⟩
    apply (ncard_le_ncard hsub (T.finite_V.subset fun _ hv => hv.1)).trans
    apply Nat.le_trans ?_ (Nat.le_add_right d _)
    by_cases hi : i = Fin.last n
    · rw [hi, hlast, ncard_empty]
      exact Nat.zero_le _
    · exact hgap (i.castPred hi)

/-- A normal disc meeting at most `2 * d + 1` vertices on its frontier
starts the maximisation at base depth `d` in the same drawing. -/
theorem WeightedCut.exists_of_small_frontier {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane} {D : Set EuclideanPlane}
    (hcomp : S.IsComposition U N) (hD : IsClosedDisc D) (hinner : P.Δ₀ ⊆ D)
    (houter : D ⊆ P.Δ) (hnormal : IsNormal P.Γ D)
    (hne : {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D}.Nonempty)
    (hsize : {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D}.ncard ≤ 2 * d + 1) :
    ∃ W : WeightedCut S U P C R d, W.disc = D := by
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo hD
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order P.Γ N.finite_V hD φ
  have hle := coreInDisc_le hcomp P D
  have hbar : Ω.bar ⊆ V(coreInDisc S U P D) := by
    intro v hv
    have h := hΩ ▸ hv
    rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc]
    exact Or.inr ⟨h.1, h.2.trans hD.isCompact.isClosed.frontier_subset⟩
  let T : Society V E := ⟨coreInDisc S U P D, Ω, S.finite_V.subset hle.vertexSet_mono,
    S.finite_E.subset hle.edgeSet_mono, hbar⟩
  have hneT : T.Ω.bar.Nonempty := hΩ.symm ▸ hne
  have hd : T.HasLinearDecompositionOfDepthLE d := by
    apply T.theorem_8_1_proof (Or.inl hneT)
    intro F hF
    have h := twice_transaction_card_le_boundary hF
    change 2 * F.ncard ≤ Ω.bar.ncard at h
    rw [hΩ] at h
    omega
  obtain ⟨W, hW, _⟩ := exists_of_bounded_cut hD hinner houter hnormal
    (T := T) le_rfl hΩ hφ hag hneT hd
  exact ⟨W, hW⟩

/-- Clean the inner cuff of a bounded-depth nested composition, then tighten
the rings in that drawing. The initial cut is the cleaned cuff. -/
theorem exists_compatible_start_of_bounded_nested_composition {s d : ℕ}
    (hcomp : S.IsComposition U N) (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {C : Fin s → Graph V E} (hC : N.IsNest P C) (hne : U.Ω.bar.Nonempty)
    (hd : U.HasLinearDecompositionOfDepthLE d) :
    ∃ (Q : Presentation N) (J : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane),
      IsClosedDisc Q.Δ₀ ∧ N.IsNest Q J ∧
      (∀ i, IsClosedDisc (R i) ∧ discBd (R i) = graphDrawingSubgraphU Q.Γ (J i)) ∧
      (∀ i, Q.Δ₀ ⊆ R i ∧ R i ⊆ Q.Δ) ∧
      (∀ i j, i < j → R i ⊆ interior (R j)) ∧
      (∀ (i : Fin s) {A : Graph V E} {u v : V}, IsGraphPathWithEnds N.G A u v →
        u ≠ v → V(A) ∩ V(J i) = {u, v} → Disjoint E(A) E(J i) →
        graphDrawingSubgraphU Q.Γ A ⊆ R i → Disjoint Q.Δ₀ (graphDrawingSubgraphU Q.Γ A) →
        (∀ j < i, Disjoint (R j) (graphDrawingSubgraphU Q.Γ A)) → False) ∧
      ∃ W : WeightedCut S U Q J R d, W.disc = Q.Δ₀ ∧ W.Ω = U.Ω ∧
        coreInDisc S U Q W.disc = U.G := by
  obtain ⟨Q, hΓ, _, _, hdisc, hclean, hnest⟩ := shrink_presented_cuff P hinner hC
  obtain ⟨J, R, hJ, hR, hcontain, horder, hchord⟩ :=
    exists_nest_without_internal_chords Q hdisc hnest
  exact ⟨Q, J, R, hdisc, hJ, hR, hcontain, horder, hchord,
    WeightedCut.exists_on_clean_cuff hcomp hdisc (hΓ.symm ▸ hclean) hne hd⟩

/-- A small original boundary gives the required depth with the reflexive
truncation, so the whole nest is retained. -/
theorem restore_of_small_outer_boundary {s : ℕ} (hc : S.IsKConnected 6)
    (hn : IsNestedSociety S s) (hsize : S.Ω.bar.ncard ≤ 4 * (79 + 2 * s) + 1) :
    ∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
      W.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s)) := by
  obtain ⟨O, hO⟩ := hn.refl_truncation
  have hne : S.Ω.bar.Nonempty ∨ S.G = ⊥ := by
    by_cases h : S.Ω.bar.Nonempty
    · exact Or.inl h
    · exact Or.inr (graph_eq_bot_of_connected_empty_boundary (by decide) hc
        (Set.not_nonempty_iff_eq_empty.mp h))
  refine ⟨S, O, hO, hn, S.theorem_8_1_proof hne _ ?_⟩
  intro F hF
  have := twice_transaction_card_le_boundary hF
  omega

end Paper2.ExtKNTW18Nest
