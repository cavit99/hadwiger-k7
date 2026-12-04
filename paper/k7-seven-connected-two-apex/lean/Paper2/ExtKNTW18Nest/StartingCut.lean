module

public import Paper2.ExtKNTW18Nest.TightNest
public import Paper2.ExtKNTW18Nest.WeightedCut
public import Paper2.ExtKNTW18Nest.StartingCutGluing
public import Paper2.ExtKNTW18Nest.StartingCutLinkage
import Paper2.ExtKNTW18Nest.EarBoundary
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section6c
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

private theorem nested_composition_of_inner_composition {I : Neighborhood V E} {s : ℕ}
    (hS : S.IsComposition U N) (hU : U.IsComposition T I) (hI : I.IsRural)
    (P : Presentation N) {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hneU : U.Ω.bar.Nonempty) (hneT : T.Ω.bar.Nonempty) :
    ∃ M : Neighborhood V E, S.IsComposition T M ∧
      ∃ Q : Presentation M, IsClosedDisc Q.Δ₀ ∧ M.IsNest Q C := by
  have hN := hS.1.1.2.1
  have hIₛ := hU.1.1.2.1.trans hS.1.1.1
  have hT := hU.1.1.1.trans hS.1.1.1
  let G := subgraphUnion S.G N.G I.G
  have hG : G ≤ S.G := subgraphUnion_le hN hIₛ
  have hNM : N.G ≤ G := le_subgraphUnion_left hN hIₛ
  have hIM : I.G ≤ G := le_subgraphUnion_right hN hIₛ
  let M : Neighborhood V E := ⟨G, N.Ω, I.Ω₀, S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono, N.bar_subset.trans hNM.vertexSet_mono,
    I.bar₀_subset.trans hIM.vertexSet_mono⟩
  have hsep : GM06.IsGraphSeparation M.G N.G I.G :=
    ⟨hNM, hIM, rfl, (edgeSet_subgraphUnion hN hIₛ).symm,
      hS.1.1.2.2.2.2.symm.mono_right hU.1.1.2.1.edgeSet_mono⟩
  have hmid := hS.2.2.1.trans hU.2.1.symm
  have hmeet : V(N.G) ∩ V(I.G) = I.Ω.bar := by
    rw [hU.2.1]
    refine subset_antisymm ?_ (subset_inter (hS.2.2.1 ▸ N.bar₀_subset) hU.1.2)
    intro v hv
    exact hS.2.2.2.symm ▸ ⟨hU.1.1.2.1.vertexSet_mono hv.2, hv.1⟩
  have hc : S.IsComposition T M := by
    refine ⟨⟨⟨hT, hG, ?_, ?_, ?_⟩, hS.1.2.trans hNM.vertexSet_mono⟩,
      hS.2.1, hU.2.2.1, ?_⟩
    · change V(T.G) ∪ (V(N.G) ∪ V(I.G)) = V(S.G)
      rw [union_left_comm, hU.1.1.2.2.1, union_comm, hS.1.1.2.2.1]
    · change E(T.G) ∪ E(G) = E(S.G)
      rw [edgeSet_subgraphUnion hN hIₛ, union_left_comm, hU.1.1.2.2.2.1,
        union_comm, hS.1.1.2.2.2.1]
    · change Disjoint E(T.G) E(G)
      rw [edgeSet_subgraphUnion hN hIₛ, disjoint_union_right]
      exact ⟨hS.1.1.2.2.2.2.mono_left hU.1.1.1.edgeSet_mono, hU.1.1.2.2.2.2⟩
    · change T.Ω.bar = V(T.G) ∩ (V(N.G) ∪ V(I.G))
      rw [hU.2.2.2, inter_union_distrib_left]
      symm
      apply union_eq_right.mpr
      rintro v ⟨hv, ho⟩
      exact ⟨hv, hU.1.2 (hS.2.2.2.symm ▸ ⟨hU.1.1.1.vertexSet_mono hv, ho⟩)⟩
  obtain ⟨Q, hQ, hnest, _⟩ := exists_nested_presentation_of_rural_union P hI hsep rfl rfl hmid hmeet
    (hU.2.1.symm ▸ hneU) (hU.2.2.1.symm ▸ hneT) hC
  exact ⟨M, hc, Q, hQ, hnest⟩

/-- Apply GM09 (6.1) inside the original cuff and glue its rural
neighbourhood into the same drawing, retaining all the original rings. -/
theorem exists_bounded_nested_composition_of_no_crooked_in_core {s : ℕ}
    (hc : S.IsKConnected 4) (hnr : ¬ S.IsRuralSociety)
    (hcomp : S.IsComposition U N) (P : Presentation N) {C : Fin s → Graph V E}
    (hC : N.IsNest P C)
    (hno : ∀ F : Set (Graph V E), U.IsCrookedTransaction F → F.ncard ≠ 24) :
    ∃ (T : Society V E) (M : Neighborhood V E) (Q : Presentation M),
      S.IsComposition T M ∧ IsClosedDisc Q.Δ₀ ∧ M.IsNest Q C ∧
      T.Ω.bar.Nonempty ∧ T.HasLinearDecompositionOfDepthLE 79 := by
  have hr : N.IsRural :=
    ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
      P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩
  have htr := isPlanarTruncation_of_composition hcomp hr
  have hneU : U.Ω.bar.Nonempty := by
    by_contra h
    exact hnr (rural_of_empty_truncation_boundary (by decide) hc htr
      (Set.not_nonempty_iff_eq_empty.mp h))
  have hcU := htr.connected hc
  obtain ⟨T, I, hTI, hI, hdT⟩ :=
    (U.theorem_6_1_proof (p := 24) (by decide) (by decide) (fun j hj => hcU j (by omega))
      (fun j hj A B hab => hcU j hj A B hab.1) hno).1
  have hneT : T.Ω.bar.Nonempty := by
    by_contra h
    have hU := rural_of_empty_truncation_boundary (by decide) hcU
      (isPlanarTruncation_of_composition hTI hI) (Set.not_nonempty_iff_eq_empty.mp h)
    exact hnr (Paper2.ExtLinkages.rural_of_rural_core hc hcomp hr hU)
  obtain ⟨M, hM, Q, hQ, hnest⟩ := nested_composition_of_inner_composition hcomp hTI hI P hC hneU hneT
  exact ⟨T, M, Q, hM, hQ, hnest, hneT, T.theorem_8_1_proof (Or.inl hneT) 79 hdT⟩

/-- If the whole original inner cuff is linked to the outer boundary,
apply the absence of a crooked transaction inside the cuff. Its bounded
core and the original rings then lie in a common presentation. -/
theorem exists_start_of_no_crooked_with_linked_cuff {s : ℕ}
    (hc : S.IsKConnected 4) (hnr : ¬ S.IsRuralSociety)
    (hcomp : S.IsComposition U N) (P : Presentation N) {C : Fin s → Graph V E}
    (hC : N.IsNest P C)
    (a : U.Ω.bar → V) (L : U.Ω.bar → Graph V E)
    (ha : ∀ x, a x ∈ N.Ω.bar)
    (hL : ∀ x, IsFromToPathWithEnds N.G (L x) N.Ω.bar U.Ω.bar (a x) x.val)
    (hdisj : Pairwise fun x y => Disjoint V(L x) V(L y))
    (hno : ¬ ∃ F : Set (Graph V E), S.IsCrookedTransaction F ∧ F.ncard = 24) :
    ∃ (T : Society V E) (M : Neighborhood V E) (Q : Presentation M)
      (J : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane),
      S.IsComposition T M ∧ IsClosedDisc Q.Δ₀ ∧ M.IsNest Q J ∧
      (∀ i, IsClosedDisc (R i) ∧ discBd (R i) = graphDrawingSubgraphU Q.Γ (J i)) ∧
      (∀ i, Q.Δ₀ ⊆ R i ∧ R i ⊆ Q.Δ) ∧ (∀ i j, i < j → R i ⊆ interior (R j)) ∧
      (∀ (i : Fin s) {A : Graph V E} {u v : V}, IsGraphPathWithEnds M.G A u v →
        u ≠ v → V(A) ∩ V(J i) = {u, v} → Disjoint E(A) E(J i) →
        graphDrawingSubgraphU Q.Γ A ⊆ R i → Disjoint Q.Δ₀ (graphDrawingSubgraphU Q.Γ A) →
        (∀ j < i, Disjoint (R j) (graphDrawingSubgraphU Q.Γ A)) → False) ∧
      Nonempty (WeightedCut S T Q J R 79) := by
  have hr : N.IsRural :=
    ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
      P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩
  have hnoU (F : Set (Graph V E)) (hF : U.IsCrookedTransaction F) : F.ncard ≠ 24 := by
    intro he
    obtain ⟨F', hF', hcard⟩ := crooked_transaction_of_linked_ends hcomp hr hF Subset.rfl
      (fun _ _ => inter_subset_right) a L ha hL hdisj
    exact hno ⟨F', hF', hcard.trans he⟩
  obtain ⟨T, M, Q, hM, hQ, hnest, hneT, hd⟩ :=
    exists_bounded_nested_composition_of_no_crooked_in_core hc hnr hcomp P hC hnoU
  obtain ⟨Q', J, R, hQ', hJ, hR, hcontain, horder, hchord, W, _⟩ :=
    exists_compatible_start_of_bounded_nested_composition hM Q hQ hnest hneT hd
  exact ⟨T, M, Q', J, R, hM, hQ', hJ, hR, hcontain, horder, hchord, ⟨W⟩⟩

/-
Adjacency of the promoted vertex does not by itself justify the slit in a
fixed drawing. If the interior of a drawn edge `a r` already meets the
frontier, normality and closedness put the endpoint `r` on the frontier
as well. If `a r` belongs to the undrawn core, a slit following that edge
requires an extension of the drawing. Even a drawn edge strictly inside
the cut away from `a` need not be reachable from the relevant boundary gap.
For the local configuration, take a crosscut from `a` to a
third outer vertex `c` that touches the inner cuff at a vertex `z`. Put `b`
on the short outer arc from `a` to `c`, with no foot between `a` and `b`.
Put the edge `a r` on the other side of the crosscut. The peripheral path
can follow that edge to the inner cuff, pass through the undrawn core and
leave the inner cuff on the side containing `b`. Its ends are consecutive
and it can avoid the crosscut except at `a`. With just these two paths the
peripheral path is induced, and deleting it leaves the crosscut's remaining
vertices connected to `c`. A slit from the open `a`–`b`
gap to `r` in the drawn annulus must cross the crosscut. Meeting an edge
interior transversely violates normality, and passing through `z` or `c`
introduces or passes another boundary vertex. Thus a relative form of
GM09 (6.1) needs control of the facial sector, or a replacement of the
peripheral path or drawing. This is a local obstruction to the slit move.
-/

/-- Restrict the outer boundary of a presented neighbourhood while retaining
the circuits and their inclusion order. The inner cuff and all ring discs
are carried by the same embedding of the old outer disc. -/
theorem exists_nested_presentation_restrict_outer {s : ℕ} (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (Ω : CyclicPerm V) (hbar : Ω.bar ⊆ N.Ω.bar)
    (horder : ∀ a b c, Ω.IsClockwise3 a b c → N.Ω.IsClockwise3 a b c) :
    let M : Neighborhood V E := {N with Ω := Ω, bar_subset := hbar.trans N.bar_subset}
    ∃ Q : Presentation M, IsClosedDisc Q.Δ₀ ∧ M.IsNest Q C := by
  dsimp only
  obtain ⟨φ, hφ, hag⟩ := P.agrees_Δ
  obtain ⟨f, g, Γ, K, hf, hg, hleft, _, hsub, hK, hKsub, _, hU,
    _, _, hdraw, _, _, hbd, hbd₀, hag', hKorder⟩ :=
    exists_clean_presentation_of_restrict_outer (hbar.trans N.bar_subset) hbar horder
      P.Γ P.Δ P.Δ₀ P.isClosedDisc_Δ P.Δ₀_subset_Δ P.U_subset P.mem_bd_Δ_iff
      P.mem_bd_Δ₀_iff φ hag P.agrees_Δ₀
  let Q : Presentation ({N with Ω := Ω, bar_subset := hbar.trans N.bar_subset} : Neighborhood V E) :=
    ⟨Γ, P.Δ, K, P.isClosedDisc_Δ, hKsub, hU, hbd, hbd₀, ⟨φ, hφ, hag'⟩, hKorder⟩
  have image_disc {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hle : D ⊆ P.Δ) :
      IsClosedDisc (f '' D) ∧ discBd (f '' D) = f '' discBd D :=
    hD.image (hf.mono hle) (hg.mono (image_mono hle)) (hleft.mono hle)
  obtain ⟨hcirc, hdisj, D, hD, hcontain, hmono⟩ := hC
  have hDisc (i : Fin s) := image_disc (hD i).1 (hcontain i).2
  refine ⟨Q, (show IsClosedDisc K from hK.symm ▸ (image_disc hinner P.Δ₀_subset_Δ).1),
    hcirc, hdisj, (fun i => f '' D i), (fun i => ⟨(hDisc i).1, ?_⟩), ?_, ?_⟩
  · rw [subBd_eq_discBd_plane (hDisc i).1, (hDisc i).2,
      ← subBd_eq_discBd_plane (hD i).1, (hD i).2, hdraw]
  · intro i
    exact ⟨(show K ⊆ f '' D i from hK ▸ image_mono (hcontain i).1),
      (image_mono (hcontain i).2).trans hsub⟩
  · exact fun i j hij => image_mono (hmono i j hij)

/-- The lift from an enlarged outer boundary keeps the same inner society
in the composition and preserves the full nest. -/
theorem nested_composition_of_outer_extension {S' : Society V E} {s : ℕ}
    (hG : S'.G = S.G) (hres : S'.Ω.IsRestriction S.Ω.bar S.Ω)
    (hcomp : S'.IsComposition U N) (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {C : Fin s → Graph V E} (hC : N.IsNest P C) :
    ∃ M : Neighborhood V E, S.IsComposition U M ∧
      ∃ Q : Presentation M, IsClosedDisc Q.Δ₀ ∧ M.IsNest Q C := by
  have hbar : S.Ω.bar ⊆ N.Ω.bar := hcomp.2.1.symm ▸ hres.bar_subset
  have horder (a b c : V) (h : S.Ω.IsClockwise3 a b c) : N.Ω.IsClockwise3 a b c :=
    hcomp.2.1.symm ▸ (hres.isClockwise3_iff.mp h).2.2.2
  let M : Neighborhood V E := {N with Ω := S.Ω, bar_subset := hbar.trans N.bar_subset}
  obtain ⟨Q, hd, hnest⟩ := exists_nested_presentation_restrict_outer P hinner hC S.Ω hbar horder
  exact ⟨M, ⟨⟨hG ▸ hcomp.1.1, hres.bar_subset.trans hcomp.1.2⟩,
    rfl, hcomp.2.2.1, hcomp.2.2.2⟩, Q, hd, hnest⟩

/-- A linear decomposition of depth `d` with more than `d` boundary
vertices on either side of a gap gives a proper separation of order at
most `d`. This detects depth growth after adding a bridge at the seam. -/
theorem no_linear_depth_of_no_small_proper_separation {d : ℕ}
    (hsize : 2 * (d + 1) ≤ S.Ω.bar.ncard)
    (hconn : ∀ L R, GM06.IsGraphSeparation S.G L R → (V(L) ∩ V(R)).ncard ≤ d →
      V(L) ⊆ V(R) ∨ V(R) ⊆ V(L)) : ¬ S.HasLinearDecompositionOfDepthLE d := by
  rintro ⟨n, t, X, hX, hd⟩
  have hn : S.Ω.bar.ncard = n := by
    rw [← hX.range_t, ncard_range_of_injective hX.injective_t, Nat.card_fin]
  obtain ⟨L, R, hsep, hL, hR, hcard⟩ := exists_bag_separation_at_linear_gap hX hd (d + 1)
  let l (i : Fin (d + 1)) : Fin n := ⟨i.val, by omega⟩
  let r (i : Fin (d + 1)) : Fin n := ⟨d + 1 + i.val, by omega⟩
  have hl : range (t ∘ l) ⊆ V(L) := by
    rintro _ ⟨i, rfl⟩
    exact (hL (l i) i.isLt).vertexSet_mono (hX.mem_vertexSet (l i))
  have hr : range (t ∘ r) ⊆ V(R) := by
    rintro _ ⟨i, rfl⟩
    exact (hR (r i) (Nat.le_add_right _ _)).vertexSet_mono (hX.mem_vertexSet (r i))
  have hli : Function.Injective l := fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)
  have hri : Function.Injective r := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun i : Fin n => i.val) h))
  have hlcard : (range (t ∘ l)).ncard = d + 1 := by
    rw [ncard_range_of_injective (hX.injective_t.comp hli), Nat.card_fin]
  have hrcard : (range (t ∘ r)).ncard = d + 1 := by
    rw [ncard_range_of_injective (hX.injective_t.comp hri), Nat.card_fin]
  have hfin : (V(L) ∩ V(R)).Finite :=
    S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)
  rcases hconn L R hsep hcard with h | h
  · have := ncard_le_ncard (subset_inter hl (hl.trans h)) hfin
    omega
  · have := ncard_le_ncard (subset_inter (hr.trans h) hr) hfin
    omega

/-
Absorption can strictly increase the linear depth at 79. In a written
example, let the core consist of five disjoint 79-vertex cliques in a chain,
with all edges between consecutive cliques. Put the vertices on the core
boundary clique by clique. Assign each clique and the edges to the next
clique to the bag at its last vertex. All other bags are edgeless on their
own clique. The depth is 79.

In the exterior, join the two end cliques by a disjoint matching, with
the matching drawn in the cuff interval containing the end cliques. Order
the two ends of the matching oppositely along the cuff. Use the other
237 vertices as row 0 of a triangulated cylinder. Its rows have vertical
edges, diagonals (j, i)–(j+1, i+1), and horizontal cycles except in row 0.
The last row is the host boundary. The cylinder draws outside the matching,
whose components are disjoint from the host boundary. The intermediate
rows give an arbitrarily long nest with the cuff at row 0 after absorption.

This host is simple and nonrural. After at most five deletions every
surviving clique vertex can reach the last row via row 0 and a surviving
vertical column. From an intermediate cylinder vertex, three paths go up
in the same, following and preceding columns, respectively using the
vertical edge, diagonal and preceding horizontal edge first. Three more
go down in the same, preceding and following columns using the reverse
vertical, reverse diagonal and following horizontal edge first. These six
paths only share their start and reach row 0 or the last row. Thus the
host is 6-connected as a society.

Absorbing the matching leaves 237 core boundary vertices. Deleting at most
79 vertices leaves all cliques nonempty, or deletes exactly one whole clique
and leaves all others intact. In the latter case the matching joins the two
sides when an intermediate clique is deleted. The enlarged core therefore
has no proper separation of order at most 79. Its linear depth exceeds 79
by the preceding theorem. The explicit drawings and graph construction in
this example are a written argument.
-/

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
