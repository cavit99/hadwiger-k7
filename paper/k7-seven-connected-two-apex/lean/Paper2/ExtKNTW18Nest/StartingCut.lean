module

public import Paper2.ExtKNTW18Nest.TightNest
public import Paper2.ExtKNTW18Nest.WeightedCut
public import Paper2.ExtKNTW18Nest.StartingCutGluing
public import Paper2.ExtKNTW18Nest.StartingCutLinkage
public import Paper2.ExtKNTW18Nest.StartingCutStrict
import Paper2.ExtKNTW18Nest.EarBoundary
import Paper2.ExtKNTW18.Triangle
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtLinkages.NestCut
import Paper2.ExtLinkages.NestedSocieties
import Mathlib.Combinatorics.Graph.Simple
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
      ∃ Q : Presentation M, IsClosedDisc Q.Δ₀ ∧ M.IsNest Q C ∧ Q.Δ₀ ⊆ P.Δ₀ ∧
        ∀ i, graphDrawingSubgraphU Q.Γ (C i) = graphDrawingSubgraphU P.Γ (C i) := by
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
  obtain ⟨Q, hQ, hnest, _, hsub, hdraw⟩ := exists_nested_presentation_of_rural_union P hI hsep rfl rfl hmid hmeet
    (hU.2.1.symm ▸ hneU) (hU.2.2.1.symm ▸ hneT) hC
  exact ⟨M, hc, Q, hQ, hnest, hsub, hdraw⟩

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
  obtain ⟨M, hM, Q, hQ, hnest, _⟩ := nested_composition_of_inner_composition hcomp hTI hI P hC hneU hneT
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

private theorem presentation_isRural (P : Presentation N) : N.IsRural :=
  ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
    P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩

/-- A starting cut on a clean cuff with a strictly enclosing tight nest. -/
structure StrictStartingCut (S : Society V E) (s : ℕ) where
  core : Society V E
  exterior : Neighborhood V E
  comp : S.IsComposition core exterior
  presentation : Presentation exterior
  cuff : IsClosedDisc presentation.Δ₀
  ring : Fin s → Graph V E
  ringDisc : Fin s → Set EuclideanPlane
  nest : exterior.IsNest presentation ring
  discs : ∀ i, IsClosedDisc (ringDisc i) ∧
    discBd (ringDisc i) = graphDrawingSubgraphU presentation.Γ (ring i)
  encloses : ∀ i, presentation.Δ₀ ⊆ interior (ringDisc i) ∧ ringDisc i ⊆ presentation.Δ
  ordered : ∀ i j, i < j → ringDisc i ⊆ interior (ringDisc j)
  disjoint_cuff : ∀ i, Disjoint V(ring i) core.Ω.bar
  tight : ∀ (i : Fin s) (A : Graph V E) (D : Set EuclideanPlane),
    IsGraphCircuit exterior.G A → IsClosedDisc D → discBd D = graphDrawingSubgraphU presentation.Γ A →
    presentation.Δ₀ ⊆ interior D → D ⊆ ringDisc i → (∀ j < i, ringDisc j ⊆ interior D) → D = ringDisc i
  depth : core.HasLinearDecompositionOfDepthLE 79
  cut : WeightedCut S core presentation ring ringDisc 79
  cut_eq : cut.disc = presentation.Δ₀

/-- The cuff lies inside every original ring, so its gap bound is
uniform and can be used with any replacement rings. -/
theorem StrictStartingCut.initial_cut_with_rings {s r : ℕ} (K : StrictStartingCut S s)
    {C : Fin r → Graph V E} {R : Fin r → Set EuclideanPlane} :
    ∃ W : WeightedCut S K.core K.presentation C R 79, W.disc = K.presentation.Δ₀ := by
  have hz (z : Sym2 V) :
      ringWeight K.presentation K.ring K.ringDisc K.cut.disc z = 0 := by
    classical
    unfold ringWeight
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro i hi
    obtain ⟨u, v, e, _, _, he, hfront, _⟩ := (Finset.mem_filter.mp hi).2
    have heN := (K.nest.1 i).1.edgeSet_mono he.edge_mem
    obtain ⟨x, hx⟩ := (graphDrawingEdgeSet_mem K.presentation.Γ heN).2.2.1.isConnected.nonempty
    have hi' : x ∈ interior (K.ringDisc i) := (K.encloses i).1
      (K.cut_eq ▸ K.cut.closedDisc.isCompact.isClosed.frontier_subset (hfront hx))
    rw [interior_eq_discInt_plane (K.discs i).1] at hi'
    exact (hi'.2 ((K.discs i).2.symm ▸
      graphDrawingEdgeSet_subset_subgraphU_of_mem K.presentation.Γ he.edge_mem hx)).elim
  let W : WeightedCut S K.core K.presentation C R 79 := {K.cut with
    gap := fun j => by
      have h := K.cut.gap j
      rw [hz, Nat.mul_zero, Nat.add_zero] at h
      exact h.trans (Nat.le_add_right _ _)}
  exact ⟨W, K.cut_eq⟩

/-- Cut a nest of depth `2 * s + 1` at its middle ring. The inner half
supplies the configuration theorem. In the bounded-depth case its rural
neighbourhood fits inside the middle cuff, retaining the outer half. -/
theorem split_nest_obstruction_or_leap_or_start {s : ℕ} (hs : 25 ≤ s)
    (hc : S.IsKConnected 6) (hsimple : S.G.Simple) (hnr : ¬ S.IsRuralSociety)
    (hn : IsNestedSociety S (2 * s + 1)) :
    (∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧ HasSocietyObstruction T) ∨
    (∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧ ExtLinkages.LeapOfFive T) ∨
    Nonempty (StrictStartingCut S s) := by
  obtain ⟨A, N, htr, P, C, _, hC⟩ := hn
  obtain ⟨A', hcomp, _, _⟩ := htr.exists_composition
  let i : Fin (2 * s + 1) := ⟨s, by omega⟩
  obtain ⟨D⟩ := ExtLinkages.exists_cut_at_ring P hC i
  obtain ⟨T, hTO, hTI, _, _⟩ := D.compose hcomp
  have hrO := presentation_isRural D.outerPresentation
  have hrI := presentation_isRural D.innerPresentation
  have htrT := isPlanarTruncation_of_composition hTO hrO
  have hc4 : S.IsKConnected 4 := fun j hj => hc j (by omega)
  have hcT := htrT.connected hc4
  have hnrT : ¬ T.IsRuralSociety := fun h => hnr (ExtLinkages.rural_of_rural_core hc4 hTO hrO h)
  have hneT : T.Ω.bar.Nonempty := by
    by_contra h
    exact hnr (rural_of_empty_truncation_boundary (by decide) hc4 htrT
      (Set.not_nonempty_iff_eq_empty.mp h))
  have hneA : A'.Ω.bar.Nonempty := by
    by_contra h
    exact hnrT (rural_of_empty_truncation_boundary (by decide) hcT
      (isPlanarTruncation_of_composition hTI hrI) (Set.not_nonempty_iff_eq_empty.mp h))
  have hdiscI : IsClosedDisc D.innerPresentation.Δ₀ := by
    rcases D.innerPresentation.agrees_Δ₀ with hempty | hdisc
    · exact (hneA.ne_empty (hTI.2.2.1 ▸ hempty.2)).elim
    · exact hdisc.1
  have hnT : IsNestedSociety T s := ⟨A', D.inner, isPlanarTruncation_of_composition hTI hrI,
    D.innerPresentation, _, hdiscI, D.inner_nest⟩
  have hn25 : D.inner.HasBreadthGe 25 := by
    let e : Fin 25 ↪ Fin i.val := ⟨Fin.castLE hs, Fin.castLE_injective hs⟩
    obtain ⟨hcir, hdis, K, hK, hcontains, horder⟩ := D.inner_nest
    exact ⟨D.innerPresentation, _, fun j => hcir (e j), fun _ _ h => hdis (e.injective.ne h),
      K ∘ e, fun j => hK (e j), fun j => hcontains (e j), fun j k h => horder (e j) (e k) h⟩
  rcases ExtLinkages.clean_configurations_or_truncation hcT hTI hrI hn25 with h | h | h | hb
  · exact Or.inl ⟨T, D.outer, htrT, hnT, Or.inr (Or.inl (hasThreeCrossedPaths_of_clean h))⟩
  · exact Or.inr (Or.inl ⟨T, D.outer, htrT, hnT, h⟩)
  · exact Or.inl ⟨T, D.outer, htrT, hnT, Or.inr (Or.inr (Or.inr (hasSeparatedDoublecross_of_open h)))⟩
  obtain ⟨U, I, hUI, hrU, hdepth⟩ := hb
  have hneU : U.Ω.bar.Nonempty := by
    by_contra h
    exact hnrT (rural_of_empty_truncation_boundary (by decide) hcT
      (isPlanarTruncation_of_composition hUI hrU) (Set.not_nonempty_iff_eq_empty.mp h))
  let e : Fin s → Fin (2 * s + 1 - (i.val + 1)) := Fin.cast (by dsimp [i]; omega)
  let Cout (j : Fin s) : Graph V E := C ⟨i.val + 1 + (e j).val, by have := (e j).isLt; omega⟩
  obtain ⟨hcir, hdis, K, hK, hcontains, horder⟩ := D.outer_nest
  have he : Function.Injective e := Fin.cast_injective _
  have hnO : D.outer.IsNest D.outerPresentation Cout :=
    ⟨fun j => hcir (e j), fun _ _ h => hdis (he.ne h), K ∘ e,
      fun j => hK (e j), fun j => hcontains (e j), fun j k h => horder (e j) (e k) h⟩
  have hOₛ := hTO.1.1.2.1
  have hclean := D.outer_clean ⟨fun _ _ _ h => hsimple.toLoopless.not_isLoopAt _ _ (h.mono hOₛ),
    fun _ _ _ _ _ _ h₁ h₂ => hsimple.eq_of_isLink (h₁.mono hOₛ) (h₂.mono hOₛ)⟩
  have hOstrict (j : Fin s) : D.outerPresentation.Δ₀ ⊆ interior (K (e j)) := by
    intro x hx
    rw [interior_eq_discInt_plane (hK (e j)).1]
    refine ⟨(hcontains (e j)).1 hx, fun hxK => ?_⟩
    have hxU : x ∈ graphDrawingSubgraphU D.outerPresentation.Γ (Cout j) :=
      (hK (e j)).2 ▸ (subBd_eq_discBd_plane (hK (e j)).1).symm ▸ hxK
    have hx₀ : x ∈ subBd D.outerPresentation.Δ₀ := by
      rw [subBd_eq_diff_interior_of_isClosed hclean.disc₀.isCompact.isClosed]
      exact ⟨hx, (D.outerPresentation.U_subset (graphDrawingSubgraphU_subset_U _ _ hxU)).2⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp (hclean.clean ⟨graphDrawingSubgraphU_subset_U _ _ hxU, hx₀⟩)
    have hvK : v ∈ V(Cout j) := mem_vertexSet_of_vertexPt_mem D.outerPresentation.Γ (hnO.1 j).1
      (D.outer.bar₀_subset hv) ((mem_vertexSet_iff D.outerPresentation.Γ (D.outer.bar₀_subset hv)).mp hxv ▸ hxU)
    have hvi : v ∈ V(C i) := D.cut_eq ▸ D.common_order ▸ hv
    exact Set.disjoint_left.mp (hC.2.1 (show (⟨i.val + 1 + (e j).val,
      by have := (e j).isLt; omega⟩ : Fin (2 * s + 1)) ≠ i from
        fun h => by have := congrArg Fin.val h; dsimp at this; omega)) hvK hvi
  obtain ⟨M, hM, Q, hQ, hnQ, hsub, hdraw⟩ :=
    nested_composition_of_inner_composition hTO hUI hrU D.outerPresentation hnO hneT hneU
  obtain ⟨Q', hΓ, _, hsub', hQ', hQclean, hnQ'⟩ := shrink_presented_cuff Q hQ hnQ
  have hstrict {j : Fin s} {R : Set EuclideanPlane} (hR : IsClosedDisc R)
      (hbd : subBd R = graphDrawingSubgraphU Q'.Γ (Cout j)) : Q'.Δ₀ ⊆ interior R := by
    have hb : subBd R = subBd (K (e j)) := by rw [hbd, hΓ, hdraw, (hK (e j)).2]
    have heq := eq_of_discBd_eq hR (hK (e j)).1
      ((subBd_eq_discBd_plane hR).symm.trans (hb.trans (subBd_eq_discBd_plane (hK (e j)).1)))
    exact heq.symm ▸ hsub'.trans (hsub.trans (hOstrict j))
  obtain ⟨J, R, hJ, hR, henc, hordered, htight⟩ := exists_strict_tight_nest Q' hnQ' @hstrict
  have hdisj (j : Fin s) : Disjoint V(J j) U.Ω.bar := by
    rw [Set.disjoint_left]
    intro v hvJ hvU
    have hvM := (hJ.1 j).1.vertexSet_mono hvJ
    have hx := (Q'.mem_bd_Δ₀_iff v hvM).mpr (hM.2.2.1.symm ▸ hvU)
      ((mem_vertexSet_iff Q'.Γ hvM).mpr rfl)
    have hx' := (henc j).1 (subBd_subset_of_isClosed hQ'.isCompact.isClosed hx)
    rw [interior_eq_discInt_plane (hR j).1] at hx'
    exact hx'.2 ((hR j).2 ▸ vertexPt_mem_subgraphU Q'.Γ hvJ (hJ.1 j).1)
  obtain ⟨W, hW, _, _⟩ := WeightedCut.exists_on_clean_cuff (C := J) (R := R)
    hM hQ' (hΓ.symm ▸ hQclean) hneU hdepth
  exact Or.inr (Or.inr ⟨⟨U, M, hM, Q', hQ', J, R, hJ, hR, henc, hordered, hdisj,
    htight, hdepth, W, hW⟩⟩)

/-- A triangle deleted in the core of a rural composition can be deleted
in the host. All exterior edges survive and the resulting composition is rural. -/
theorem lift_rural_triangle_deletion {A : Graph V E}
    (hc : S.IsKConnected 6) (hcomp : S.IsComposition U N) (hr : N.IsRural)
    (hA : IsTriangle U.G A) (hG : T.G = U.G.deleteEdges E(A)) (hΩ : T.Ω = U.Ω)
    (hT : T.IsRuralSociety) :
    ∃ W : Society V E, IsTriangle S.G A ∧ W.G = S.G.deleteEdges E(A) ∧ W.Ω = S.Ω ∧
      W.IsRuralSociety := by
  let W : Society V E := {S with
    G := S.G.deleteEdges E(A)
    finite_E := S.finite_E.subset (deleteEdges_le (G := S.G)).edgeSet_mono }
  have hS := hcomp.1.1
  have htri : IsTriangle S.G A := ⟨⟨hA.1.1.trans hS.1, hA.1.2⟩, hA.2⟩
  have hdis := hS.2.2.2.2.mono_left hA.1.1.edgeSet_mono
  have hN : N.G ≤ W.G := (Compatible.of_le_le hS.2.1 deleteEdges_le).le_iff.mpr
    ⟨hS.2.1.vertexSet_mono, fun e he => ⟨hS.2.1.edgeSet_mono he,
      fun ha => Set.disjoint_left.mp hdis ha he⟩⟩
  have hV : V(T.G) = V(U.G) := hG.symm ▸ rfl
  have hCW : W.IsComposition T N := by
    refine ⟨⟨⟨hG.symm ▸ deleteEdges_mono_left hS.1 E(A), hN, ?_, ?_, ?_⟩,
      hcomp.1.2⟩, hcomp.2.1, hcomp.2.2.1.trans hΩ.symm, ?_⟩
    · rw [hV]; exact hS.2.2.1
    · rw [hG]
      change (E(U.G) \ E(A)) ∪ E(N.G) = E(S.G) \ E(A)
      rw [← hS.2.2.2.1, union_sdiff_distrib, sdiff_eq_left.mpr hdis.symm]
    · rw [hG]
      exact hS.2.2.2.2.mono_left (deleteEdges_le (G := U.G)).edgeSet_mono
    · rw [hΩ, hV]; exact hcomp.2.2.2
  exact ⟨W, htri, rfl, rfl, ExtLinkages.rural_of_rural_core
    (connected_after_deleting_triangle hc htri rfl rfl) hCW hr hT⟩

/-- Replay the three outcomes of the leap upgrade on a planar truncation. -/
theorem lift_leap_upgrade_from_truncation {s : ℕ} (hc : S.IsKConnected 6)
    (htr : IsPlanarTruncation S U N) (hn : IsNestedSociety U s)
    (h : IsNearlyRural U ∨
      (∃ (A : Graph V E) (T : Society V E),
        IsTriangle U.G A ∧ T.G = U.G.deleteEdges E(A) ∧ T.Ω = U.Ω ∧ T.IsRuralSociety) ∨
      HasSocietyObstruction U) :
    IsNearlyRural S ∨
    (∃ (A : Graph V E) (W : Society V E),
      IsTriangle S.G A ∧ W.G = S.G.deleteEdges E(A) ∧ W.Ω = S.Ω ∧ W.IsRuralSociety) ∨
    (∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧ HasSocietyObstruction W) := by
  obtain ⟨N', hc', hr'⟩ := htr.exists_composition_with_same_core
  rcases h with h | ⟨A, T, hA, hG, hΩ, hr⟩ | h
  · exact Or.inl (nearlyRural_of_nearlyRural_core (fun k hk => hc k (by omega)) hc' hr' h)
  · obtain ⟨W, hW⟩ := lift_rural_triangle_deletion hc hc' hr' hA hG hΩ hr
    exact Or.inr (Or.inl ⟨A, W, hW⟩)
  · exact Or.inr (Or.inr ⟨U, N, htr, hn, h⟩)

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
