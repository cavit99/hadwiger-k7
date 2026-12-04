module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.Lawns
import GraphMinor.GM09.Section10g

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

/-- A normal disc in a drawing separates the graph at precisely the
vertices drawn on its boundary. Assign edges drawn on the boundary to
the inside. The boundary can pass through faces. -/
theorem separation_of_normal_disc (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hnormal : ∀ e ∈ E(G), (graphDrawingEdgeSet Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet Γ e ⊆ frontier D) :
    ∃ A B : Graph V E, IsGraphSeparation G A B ∧
      V(A) = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ D} ∧
      V(B) = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ (interior D)ᶜ} ∧
      V(A) ∩ V(B) = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D} ∧
      E(A) = {e ∈ E(G) | graphDrawingEdgeSet Γ e ⊆ D} ∧
      graphDrawingSubgraphU Γ A ⊆ D ∧ graphDrawingSubgraphU Γ B ⊆ (interior D)ᶜ := by
  have hcl := hD.isCompact.isClosed
  let I := {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ D}
  let O := {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ (interior D)ᶜ}
  let F := {e | graphDrawingEdgeSet Γ e ⊆ D}
  let A := (G.induce I).restrict F
  let B := (G.induce O).restrict Fᶜ
  have hA : A ≤ G := restrict_le.trans (induce_le (fun _ h => h.1))
  have hB : B ≤ G := restrict_le.trans (induce_le (fun _ h => h.1))
  have hside {e : E} (he : e ∈ E(G)) (hf : e ∉ F) :
      closure (graphDrawingEdgeSet Γ e) ⊆ (interior D)ᶜ := by
    apply closure_minimal _ isOpen_interior.isClosed_compl
    have hmiss : Disjoint (graphDrawingEdgeSet Γ e) (discBd D) := by
      rw [← frontier_eq_discBd_plane hD, Set.disjoint_iff_inter_eq_empty]
      by_contra h
      exact hf ((hnormal e he (Set.nonempty_iff_ne_empty.mpr h)).trans
        (frontier_subset_iff_isClosed.mpr hcl))
    have hconn := (graphDrawingEdgeSet_mem Γ he).2.2.1.isConnected.isPreconnected
    rcases subset_interior_or_compl hD hconn hmiss with h | h
    · exact (hf (h.trans interior_subset)).elim
    · exact h.trans (compl_subset_compl.mpr interior_subset)
  have hinside {e : E} (he : e ∈ E(G)) (hf : e ∈ F) : e ∈ E(A) := by
    obtain ⟨u, v, h⟩ := G.exists_isLink_of_mem_edgeSet he
    have hsub := closure_minimal hf hcl
    exact (show A.IsLink e u v from
      ⟨hf, h, ⟨h.left_mem, (graphDrawingVertexSet_subset_closure_edge Γ h).trans hsub⟩,
        ⟨h.right_mem, (graphDrawingVertexSet_subset_closure_edge Γ h.symm).trans hsub⟩⟩).edge_mem
  have houtside {e : E} (he : e ∈ E(G)) (hf : e ∉ F) : e ∈ E(B) := by
    obtain ⟨u, v, h⟩ := G.exists_isLink_of_mem_edgeSet he
    exact (show B.IsLink e u v from
      ⟨hf, h, ⟨h.left_mem, (graphDrawingVertexSet_subset_closure_edge Γ h).trans (hside he hf)⟩,
        ⟨h.right_mem, (graphDrawingVertexSet_subset_closure_edge Γ h.symm).trans (hside he hf)⟩⟩).edge_mem
  refine ⟨A, B, ⟨hA, hB, ?_, ?_, ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine (union_subset hA.vertexSet_mono hB.vertexSet_mono).antisymm ?_
    intro v hv
    rw [show V(A) = I from rfl, show V(B) = O from rfl]
    by_cases hin : graphDrawingVertexSet Γ v ⊆ D
    · exact Or.inl ⟨hv, hin⟩
    · right
      refine ⟨hv, ?_⟩
      rw [graphDrawingVertexSet_eq_singleton Γ hv] at hin ⊢
      exact singleton_subset_iff.mpr (fun hi => hin (singleton_subset_iff.mpr (interior_subset hi)))
  · refine (union_subset hA.edgeSet_mono hB.edgeSet_mono).antisymm ?_
    intro e he
    by_cases hf : e ∈ F
    · exact Or.inl (hinside he hf)
    · exact Or.inr (houtside he hf)
  · exact disjoint_compl_right.mono inter_subset_right inter_subset_right
  · change I ∩ O = _
    rw [hcl.frontier_eq]
    exact Set.ext fun _ => ⟨fun h => ⟨h.1.1, fun _ hx => ⟨h.1.2 hx, h.2.2 hx⟩⟩,
      fun h => ⟨⟨h.1, fun _ hx => (h.2 hx).1⟩, h.1, fun _ hx => (h.2 hx).2⟩⟩
  · exact Set.Subset.antisymm (fun _ h => ⟨hA.edgeSet_mono h, h.2⟩)
      (fun _ h => hinside h.1 h.2)
  · rintro z (hz | hz)
    · obtain ⟨v, hv, hz⟩ := mem_iUnion₂.mp hz
      exact hv.2 hz
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
      exact closure_minimal he.2 hcl hz
  · rintro z (hz | hz)
    · obtain ⟨v, hv, hz⟩ := mem_iUnion₂.mp hz
      exact hv.2 hz
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
      exact hside (hB.edgeSet_mono he) he.2 hz

private theorem normal_disc_boundary_order {N : Neighborhood V E} (P : Presentation N)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hne : {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D}.Nonempty) :
    ∃ (Ω : CyclicPerm V) (φ : Circle ≃ₜ subBd D), IsClockwiseDiscHomeo D φ ∧
      Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D} ∧
      DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ := by
  classical
  have hfront : frontier D = subBd D :=
    (frontier_eq_discBd_plane hD).trans (subBd_eq_discBd_plane hD).symm
  let T := {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D}
  have ht (v : V) (hv : v ∈ V(N.G)) :
      graphDrawingVertexSet P.Γ v = {vertexPt P.Γ v} := by
    rw [graphDrawingVertexSet_eq_singleton P.Γ hv]
    simp [vertexPt, hv]
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo hD
  obtain ⟨Ω, hΩ, hag⟩ := exists_cyclicPerm_agrees_of_injOn φ (vertexPt P.Γ)
    (N.finite_V.subset (fun v (h : v ∈ T) => h.1)) hne
    (by
      intro u hu v hv h
      apply graphDrawingVertexSet_inj P.Γ (x := vertexPt P.Γ u)
      · rw [ht u hu.1]
        rfl
      · rw [ht v hv.1, h]
        rfl)
    (by
      intro v hv
      have hdv := hv.2
      rw [ht v hv.1, singleton_subset_iff, hfront] at hdv
      exact hdv)
  have hag' : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ := by
    refine ⟨fun v hv => hfront ▸ (hΩ ▸ hv : v ∈ T).2, ?_⟩
    intro u v w hcw
    obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := hag.2 u v w hcw
    have hu : u ∈ V(N.G) := (hΩ ▸ hcw.2.1 u (by simp) : u ∈ T).1
    have hv : v ∈ V(N.G) := (hΩ ▸ hcw.2.1 v (by simp) : v ∈ T).1
    have hw : w ∈ V(N.G) := (hΩ ▸ hcw.2.1 w (by simp) : w ∈ T).1
    exact ⟨a, b, c, hab, hbc, hca, ht u hu ▸ ha, ht v hv ▸ hb, ht w hw ▸ hc⟩
  exact ⟨Ω, φ, hφ, hΩ, hag'⟩

private theorem presentations_at_ordered_normal_disc {N : Neighborhood V E} (P : Presentation N)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (h₀D : P.Δ₀ ⊆ D) (hDΔ : D ⊆ P.Δ)
    (hnormal : ∀ e ∈ E(N.G), (graphDrawingEdgeSet P.Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet P.Γ e ⊆ frontier D)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hCD : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ D) :
    ∃ I O : Neighborhood V E, IsGraphSeparation N.G I.G O.G ∧
      I.Ω₀ = N.Ω₀ ∧ O.Ω = N.Ω ∧ I.Ω = O.Ω₀ ∧ V(I.G) ∩ V(O.G) = I.Ω.bar ∧
      I.Ω = Ω ∧
      V(I.G) = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ D} ∧
      E(I.G) = {e ∈ E(N.G) | graphDrawingEdgeSet P.Γ e ⊆ D} ∧
      ∃ (Pi : Presentation I) (Po : Presentation O),
        Pi.Δ₀ = P.Δ₀ ∧ Pi.Δ = D ∧ Po.Δ₀ = D ∧ I.IsNest Pi C ∧
          ∀ j, graphDrawingSubgraphU Pi.Γ (C j) = graphDrawingSubgraphU P.Γ (C j) := by
  obtain ⟨A, B, hsep, hA, hB, hmeet, hAE, hAU, hBU⟩ :=
    separation_of_normal_disc P.Γ hD hnormal
  have hfront : frontier D = subBd D :=
    (frontier_eq_discBd_plane hD).trans (subBd_eq_discBd_plane hD).symm
  have hAi : N.Ω₀.bar ⊆ V(A) := by
    intro v hv
    have hvN := N.bar₀_subset hv
    rw [hA]
    refine ⟨hvN, ?_⟩
    have hvD := (P.mem_bd_Δ₀_iff v hvN).mpr hv
    have hdisc := (isClosedDisc_Δ₀_and_mem_of_mem_bar₀ P hv).1
    exact hvD.trans ((subBd_subset_of_isClosed hdisc.isCompact.isClosed).trans h₀D)
  have hBo : N.Ω.bar ⊆ V(B) := by
    intro v hv
    have hvN := N.bar_subset hv
    rw [hB]
    refine ⟨hvN, fun z hz hzi => ?_⟩
    have hb := (P.mem_bd_Δ_iff v hvN).mpr hv hz
    have he : subBd P.Δ = frontier P.Δ :=
      (subBd_eq_discBd_plane P.isClosedDisc_Δ).trans (frontier_eq_discBd_plane P.isClosedDisc_Δ).symm
    have hf : z ∈ frontier P.Δ := he ▸ hb
    rw [P.isClosedDisc_Δ.isCompact.isClosed.frontier_eq] at hf
    exact hf.2 (interior_mono hDΔ hzi)
  have hcut : V(A) ∩ V(B) = Ω.bar := hmeet.trans hΩ.symm
  let I : Neighborhood V E := ⟨A, Ω, N.Ω₀, N.finite_V.subset hsep.1.vertexSet_mono,
    N.finite_E.subset hsep.1.edgeSet_mono, hcut ▸ inter_subset_left, hAi⟩
  let O : Neighborhood V E := ⟨B, N.Ω, Ω, N.finite_V.subset hsep.2.1.vertexSet_mono,
    N.finite_E.subset hsep.2.1.edgeSet_mono, hBo, hcut ▸ inter_subset_right⟩
  have hbd (v : V) (hv : v ∈ V(N.G)) : graphDrawingVertexSet P.Γ v ⊆ subBd D ↔ v ∈ Ω.bar := by
    rw [← hfront, hΩ]
    exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  have hIu : graphDrawingSubgraphU P.Γ I.G ⊆ D \ interior P.Δ₀ :=
    fun z hz => ⟨hAU hz, (P.U_subset (graphDrawingSubgraphU_subset_U _ _ hz)).2⟩
  have hOu : graphDrawingSubgraphU P.Γ O.G ⊆ P.Δ \ interior D :=
    fun z hz => ⟨(P.U_subset (graphDrawingSubgraphU_subset_U _ _ hz)).1, hBU hz⟩
  obtain ⟨Pi, hPi, hPi₀, _, hdraw⟩ := P.exists_of_le (N' := I) hsep.1 hD h₀D hIu
    (fun v hv => hbd v (hsep.1.vertexSet_mono hv))
    (fun v hv => P.mem_bd_Δ₀_iff v (hsep.1.vertexSet_mono hv)) ⟨φ, hφ, hag⟩ P.agrees_Δ₀
  obtain ⟨Po, _, hPo₀, _, _⟩ := P.exists_of_le (N' := O) hsep.2.1 P.isClosedDisc_Δ hDΔ hOu
    (fun v hv => P.mem_bd_Δ_iff v (hsep.2.1.vertexSet_mono hv))
    (fun v hv => hbd v (hsep.2.1.vertexSet_mono hv)) P.agrees_Δ (Or.inr ⟨hD, φ, hφ, hag⟩)
  have hCA (j : Fin s) : C j ≤ A := by
    rw [(Compatible.of_le_le (hC.1 j).1 hsep.1).le_iff, hA, hAE]
    exact ⟨fun v hv => ⟨(hC.1 j).1.vertexSet_mono hv,
      (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv).trans (hCD j)⟩,
      fun e he => ⟨(hC.1 j).1.edgeSet_mono he,
        (graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he).trans (hCD j)⟩⟩
  refine ⟨I, O, hsep, rfl, rfl, rfl, hcut, rfl, hA, hAE,
    Pi, Po, hPi₀, hPi, hPo₀, ?_, fun j => hdraw _ (hCA j)⟩
  obtain ⟨K, hK, hc, hm⟩ := hC.2.2
  refine ⟨fun j => ⟨hCA j, (hC.1 j).2⟩, hC.2.1, K,
    fun j => ⟨(hK j).1, (hK j).2.trans (hdraw _ (hCA j)).symm⟩, ?_, hm⟩
  intro j
  rw [hPi, hPi₀]
  refine ⟨(hc j).1, subset_of_discBd_subset hD (hK j).1 ?_⟩
  rw [discBd_eq_subBd (hK j).1, (hK j).2]
  exact hCD j

/-- Cutting a normal disc preserves the rings and their drawings on its
inside, with the same cyclic order on both sides of the cut. -/
theorem presentations_at_normal_disc {N : Neighborhood V E} (P : Presentation N)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (h₀D : P.Δ₀ ⊆ D) (hDΔ : D ⊆ P.Δ)
    (hnormal : ∀ e ∈ E(N.G), (graphDrawingEdgeSet P.Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet P.Γ e ⊆ frontier D)
    (hne : {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D}.Nonempty)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hCD : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ D) :
    ∃ I O : Neighborhood V E, IsGraphSeparation N.G I.G O.G ∧
      I.Ω₀ = N.Ω₀ ∧ O.Ω = N.Ω ∧ I.Ω = O.Ω₀ ∧ V(I.G) ∩ V(O.G) = I.Ω.bar ∧
      I.Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D} ∧
      ∃ (Pi : Presentation I) (Po : Presentation O),
        Pi.Δ₀ = P.Δ₀ ∧ Pi.Δ = D ∧ Po.Δ₀ = D ∧ I.IsNest Pi C ∧
          ∀ j, graphDrawingSubgraphU Pi.Γ (C j) = graphDrawingSubgraphU P.Γ (C j) := by
  obtain ⟨Ω, φ, hφ, hΩ, hag⟩ := normal_disc_boundary_order P hD hne
  obtain ⟨I, O, hs, hI, hO, ho, hm, heq, _, _, hp⟩ :=
    presentations_at_ordered_normal_disc P hD h₀D hDΔ hnormal hφ hΩ hag hC hCD
  exact ⟨I, O, hs, hI, hO, ho, hm, heq ▸ hΩ, hp⟩

/-- A normal disc cut retains the prescribed clockwise boundary order,
the original core, and precisely the drawn part on its inside. -/
theorem nested_truncation_of_ordered_normal_disc
    {S U' : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition U' N)
    (P : Presentation N) (hdisc : IsClosedDisc P.Δ₀)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (h₀D : P.Δ₀ ⊆ D) (hDΔ : D ⊆ P.Δ)
    (hnormal : ∀ e ∈ E(N.G), (graphDrawingEdgeSet P.Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet P.Γ e ⊆ frontier D)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hCD : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ D) :
    ∃ W O, ExtKNTW18.IsPlanarTruncation S W O ∧
      W.Ω = Ω ∧
      V(W.G) = V(U'.G) ∪ {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ D} ∧
      E(W.G) = E(U'.G) ∪ {e ∈ E(N.G) | graphDrawingEdgeSet P.Γ e ⊆ D} ∧
      ExtKNTW18.IsNestedSociety W s := by
  obtain ⟨I, O, hsep, hI, hO, ho, hm, heq, hV, hE, Pi, Po, hPi₀, _, _, hn, _⟩ :=
    presentations_at_ordered_normal_disc P hD h₀D hDΔ hnormal hφ hΩ hag hC hCD
  have h := hcomp.1.1
  have hA : I.G ≤ S.G := hsep.1.trans h.2.1
  have hB : O.G ≤ S.G := hsep.2.1.trans h.2.1
  have hU'I : V(U'.G) ∩ V(I.G) = U'.Ω.bar := by
    refine subset_antisymm ?_ (subset_inter U'.bar_subset ?_)
    · exact (inter_subset_inter_right _ hsep.1.vertexSet_mono).trans hcomp.2.2.2.symm.subset
    · rw [← hcomp.2.2.1, ← hI]
      exact I.bar₀_subset
  let H := subgraphUnion S.G U'.G I.G
  have hH : H ≤ S.G := subgraphUnion_le h.1 hA
  let W : Society V E := ⟨H, I.Ω, S.finite_V.subset hH.vertexSet_mono,
    S.finite_E.subset hH.edgeSet_mono, I.bar_subset.trans subset_union_right⟩
  have hWI : W.IsComposition U' I :=
    ⟨⟨⟨le_subgraphUnion_left h.1 hA, le_subgraphUnion_right h.1 hA, rfl,
      (edgeSet_subgraphUnion h.1 hA).symm, h.2.2.2.2.mono_right hsep.1.edgeSet_mono⟩,
      I.bar_subset⟩, rfl, hI.trans hcomp.2.2.1, hU'I.symm⟩
  have hWO : S.IsComposition W O := by
    refine ⟨⟨⟨hH, hB, ?_, ?_, ?_⟩, ?_⟩, hO.trans hcomp.2.1, ho.symm, ?_⟩
    · rw [vertexSet_subgraphUnion, union_assoc, hsep.2.2.1, h.2.2.1]
    · rw [edgeSet_subgraphUnion h.1 hA, union_assoc, hsep.2.2.2.1, h.2.2.2.1]
    · rw [edgeSet_subgraphUnion h.1 hA, disjoint_union_left]
      exact ⟨h.2.2.2.2.mono_right hsep.2.1.edgeSet_mono, hsep.2.2.2.2⟩
    · exact (hO.trans hcomp.2.1) ▸ O.bar_subset
    · rw [vertexSet_subgraphUnion, union_inter_distrib_right, hm]
      refine (union_eq_right.mpr ?_).symm
      intro v hv
      have hv' : v ∈ U'.Ω.bar := hcomp.2.2.2.symm ▸ ⟨hv.1, hsep.2.1.vertexSet_mono hv.2⟩
      exact hm ▸ ⟨(hU'I.symm ▸ hv' : v ∈ V(U'.G) ∩ V(I.G)).2, hv.2⟩
  have hrural {M : Neighborhood V E} (Q : Presentation M) : M.IsRural :=
    ⟨Q.Γ, Q.Δ, Q.Δ₀, Q.isClosedDisc_Δ, Q.Δ₀_subset_Δ, Q.U_subset, Q.mem_bd_Δ_iff,
      Q.mem_bd_Δ₀_iff, Q.agrees_Δ, Q.agrees_Δ₀⟩
  refine ⟨W, O, ExtKNTW18.isPlanarTruncation_of_composition hWO (hrural Po), heq,
    ?_, ?_,
    U', I, ExtKNTW18.isPlanarTruncation_of_composition hWI (hrural Pi), Pi, C, hPi₀.symm ▸ hdisc, hn⟩
  · change V(H) = _
    rw [vertexSet_subgraphUnion, hV]
  · change E(H) = _
    rw [edgeSet_subgraphUnion h.1 hA, hE]

/-- A normal disc containing the original inner cuff and all ring
drawings produces an equally nested planar truncation. -/
theorem nested_truncation_of_normal_disc
    {S U : Society V E} {N : Neighborhood V E} (htr : ExtKNTW18.IsPlanarTruncation S U N)
    (P : Presentation N) (hdisc : IsClosedDisc P.Δ₀)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (h₀D : P.Δ₀ ⊆ D) (hDΔ : D ⊆ P.Δ)
    (hnormal : ∀ e ∈ E(N.G), (graphDrawingEdgeSet P.Γ e ∩ frontier D).Nonempty →
      graphDrawingEdgeSet P.Γ e ⊆ frontier D)
    (hne : {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D}.Nonempty)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hCD : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ D) :
    ∃ W O, ExtKNTW18.IsPlanarTruncation S W O ∧
      W.Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D} ∧
      ExtKNTW18.IsNestedSociety W s := by
  obtain ⟨U', hcomp, _, _⟩ := htr.exists_composition
  obtain ⟨Ω, φ, hφ, hΩ, hag⟩ := normal_disc_boundary_order P hD hne
  obtain ⟨W, O, ht, heq, _, _, hn⟩ :=
    nested_truncation_of_ordered_normal_disc hcomp P hdisc hD h₀D hDΔ hnormal hφ hΩ hag hC hCD
  exact ⟨W, O, ht, heq ▸ hΩ, hn⟩

end Paper2.ExtKNTW18Leaps
