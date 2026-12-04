module

public import Paper2.ExtLinkages.NestCut
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.EarCompare
import GraphMinor.GM06.Section4Subarc
import GraphMinor.Surface.DiscArcs

/-! Cutting an annular presentation along a path on the exterior side of
the inner disc. The path becomes part of the retained outer boundary. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
open GraphMinor.Surface Topology

/-- Re-embed a nested annulus so that its drawing meets the outer rim
only at the marked vertices. -/
theorem exists_outer_clean_nest {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    (h₀ : IsClosedDisc P.Δ₀) {m : ℕ} {C : Fin m → Graph V E} (hC : N.IsNest P C) :
    ∃ P' : Presentation N, IsClosedDisc P'.Δ₀ ∧ N.IsNest P' C ∧
      P'.Γ.drawing.U ∩ subBd P'.Δ = ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P'.Γ v := by
  obtain ⟨hC, hd, D, hD, hDs, hm⟩ := hC
  obtain ⟨φ, hφ, ha⟩ := P.agrees_Δ
  obtain ⟨f, f', Γ, Δ₀, hf, hf', hleft, _, hfsub, hΔ₀, hΔ₀sub, _, hU, _, _, hdraw, hclean, _,
    hbd, hbd₀, hagree, hagree₀⟩ :=
    exists_clean_presentation_of_restrict_outer N.bar_subset Subset.rfl
      (fun _ _ _ h => h) P.Γ P.Δ P.Δ₀ P.isClosedDisc_Δ P.Δ₀_subset_Δ P.U_subset
      P.mem_bd_Δ_iff P.mem_bd_Δ₀_iff φ ha P.agrees_Δ₀
  let P' : Presentation N :=
    ⟨Γ, P.Δ, Δ₀, P.isClosedDisc_Δ, hΔ₀sub, hU, hbd, hbd₀, ⟨φ, hφ, hagree⟩, hagree₀⟩
  refine ⟨P', ?_, ⟨hC, hd, fun i => f '' D i, ?_, ?_, ?_⟩, hclean⟩
  · change IsClosedDisc Δ₀
    exact hΔ₀.symm ▸ (h₀.image (hf.mono P.Δ₀_subset_Δ)
      (hf'.mono (image_mono P.Δ₀_subset_Δ)) (hleft.mono P.Δ₀_subset_Δ)).1
  · intro i
    have hsub := (hDs i).2
    obtain ⟨hd', hb'⟩ := (hD i).1.image (hf.mono hsub) (hf'.mono (image_mono hsub)) (hleft.mono hsub)
    refine ⟨hd', ?_⟩
    change subBd (f '' D i) = graphDrawingSubgraphU Γ (C i)
    rw [subBd_eq_discBd_plane hd', hb', ← subBd_eq_discBd_plane (hD i).1, (hD i).2, hdraw]
  · intro i
    change Δ₀ ⊆ f '' D i ∧ f '' D i ⊆ P.Δ
    rw [hΔ₀]
    exact ⟨image_mono (hDs i).1, (image_mono (hDs i).2).trans hfsub⟩
  · exact fun i j hij => image_mono (hm i j hij)

/-- An outer-clean drawing makes a boundary path with no other marked
vertices into a proper chord of the outer disc. -/
theorem chord_boundary_of_outer_clean {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    (hclean : P.Γ.drawing.U ∩ subBd P.Δ ⊆ ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet P.Γ v)
    {Q : Graph V E} {x y : V} (hQ : IsGraphPathWithEnds N.G Q x y)
    (hx : x ∈ N.Ω.bar) (hy : y ∈ N.Ω.bar) (hQbar : V(Q) ∩ N.Ω.bar ⊆ {x, y}) :
    graphDrawingSubgraphU P.Γ Q ∩ subBd P.Δ =
      graphDrawingVertexSet P.Γ x ∪ graphDrawingVertexSet P.Γ y := by
  apply subset_antisymm
  · rintro z ⟨hz, hzbd⟩
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp
      (hclean ⟨graphDrawingSubgraphU_subset_U P.Γ Q hz, hzbd⟩)
    have hvG := N.bar_subset hv
    have hsub : graphDrawingVertexSet P.Γ v ⊆ graphDrawingSubgraphU P.Γ Q := by
      rw [graphDrawingVertexSet_eq_singleton P.Γ hvG, singleton_subset_iff]
      rw [graphDrawingVertexSet_eq_singleton P.Γ hvG] at hzv
      exact hzv ▸ hz
    rcases hQbar ⟨mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU P.Γ hQ.le hvG hsub,
      hv⟩ with h | h
    · exact Or.inl (h ▸ hzv)
    · exact Or.inr (h ▸ hzv)
  · exact union_subset
      (subset_inter (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hQ.left_mem)
        ((P.mem_bd_Δ_iff x (N.bar_subset hx)).mpr hx))
      (subset_inter (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hQ.right_mem)
        ((P.mem_bd_Δ_iff y (N.bar_subset hy)).mpr hy))

/-- When an outer chord misses a ring, its entire drawing lies outside
the closed disc of that ring. -/
theorem disjoint_ring_disc_of_chord {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    {Q C : Graph V E} {x y : V} (hQ : IsGraphPathWithEnds N.G Q x y) (hx : x ∈ N.Ω.bar)
    (hC : C ≤ N.G) (hd : Disjoint V(Q) V(C)) {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hDΔ : D ⊆ P.Δ) (hbd : subBd D = graphDrawingSubgraphU P.Γ C) :
    Disjoint D (graphDrawingSubgraphU P.Γ Q) := by
  have hdisj : Disjoint (graphDrawingSubgraphU P.Γ Q) (discBd D) := by
    rw [← subBd_eq_discBd_plane hD, hbd, Set.disjoint_left]
    intro z hz hz'
    obtain ⟨v, hv, hv'⟩ := nonempty_inter_vertexSet_of_nonempty_inter_subgraphU P.Γ hQ.le hC
      ⟨z, hz, hz'⟩
    exact Set.disjoint_left.mp hd hv hv'
  rcases subset_interior_or_compl hD (isPreconnected_graphDrawingSubgraphU P.Γ hQ) hdisj with h | h
  · have hxG := N.bar_subset hx
    let z := (P.Γ.iso.vertexEquiv ⟨x, hxG⟩).val
    have hz : z ∈ graphDrawingVertexSet P.Γ x := ⟨hxG, rfl⟩
    have hzbd := (P.mem_bd_Δ_iff x hxG).mpr hx hz
    rw [subBd_eq_frontier] at hzbd
    exact (Set.disjoint_left.mp disjoint_interior_frontier
      (interior_mono hDΔ (h (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hQ.left_mem hz)))
      hzbd).elim
  · exact Set.disjoint_left.mpr fun z hz hz' => h hz' hz

/-- A cut along an outer boundary chord, with the side containing the
original inner disc retained. -/
structure CuffChordCut {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    (Q : Graph V E) (x y : V) where
  retained : Neighborhood V E
  retainedPresentation : Presentation retained
  discarded : Graph V E
  discardedDisc : Set EuclideanPlane
  discardedDisc_closed : IsClosedDisc discardedDisc
  separation : IsGraphSeparation N.G retained.G discarded
  interface : V(retained.G) ∩ V(discarded) = V(Q)
  chord_le : Q ≤ retained.G
  inner_order : retained.Ω₀ = N.Ω₀
  inner_disc : retainedPresentation.Δ₀ = P.Δ₀
  outer_subset : retainedPresentation.Δ ⊆ P.Δ
  outer_cover : retainedPresentation.Δ ∪ discardedDisc = P.Δ
  outer_inter : retainedPresentation.Δ ∩ discardedDisc = graphDrawingSubgraphU P.Γ Q
  retains_disc : ∀ {D : Set EuclideanPlane}, IsClosedDisc D → P.Δ₀ ⊆ D → D ⊆ P.Δ →
    Disjoint D (graphDrawingSubgraphU P.Γ Q) → D ⊆ retainedPresentation.Δ
  retained_vertex : ∀ v ∈ V(retained.G), graphDrawingVertexSet retainedPresentation.Γ v =
    graphDrawingVertexSet P.Γ v
  retained_drawing : ∀ H ≤ retained.G, graphDrawingSubgraphU retainedPresentation.Γ H =
    graphDrawingSubgraphU P.Γ H
  discarded_drawing : graphDrawingSubgraphU P.Γ discarded ⊆ discardedDisc
  outer_arc : Set EuclideanPlane
  arc_component : outer_arc ∈ componentsIn
    (subBd P.Δ \ (graphDrawingVertexSet P.Γ x ∪ graphDrawingVertexSet P.Γ y))
  outer_boundary : subBd retainedPresentation.Δ = outer_arc ∪ graphDrawingSubgraphU P.Γ Q
  boundary_vertices : retained.Ω.bar = V(Q) ∪ (V(retained.G) ∩ N.Ω.bar)

private theorem chord_sides {D A B F : Set EuclideanPlane}
    (hU : A ∪ B = D) (hI : A ∩ B = F)
    (hc : componentsIn (D \ F) = {A \ F, B \ F}) :
    IsArcSides D F ∅ ∅ (A \ F) (B \ F) := by
  refine ⟨by rw [← union_sdiff_distrib, hU], ?_, ?_, by simp, by simp⟩
  · exact Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 (hI ▸ ⟨h₁.1, h₂.1⟩))
  · intro Z hZ hp
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact Or.inl (empty_subset _)
    have hmem : connectedComponentIn (D \ F) z ∈ ({A \ F, B \ F} : Set (Set EuclideanPlane)) :=
      hc ▸ ⟨z, hZ hz, rfl⟩
    have hsub := hp.subset_connectedComponentIn hz hZ
    rcases hmem with h | h
    · exact Or.inl (h ▸ hsub)
    · exact Or.inr (h ▸ hsub)

/-- Cut a presented annulus at a proper chord avoiding its inner disc.
The chord edges belong to the retained side. -/
theorem exists_cuffChordCut {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    (h₀ : IsClosedDisc P.Δ₀) {Q : Graph V E} {x y : V}
    (hQ : IsGraphPathWithEnds N.G Q x y) (hxy : x ≠ y)
    (hcap : graphDrawingSubgraphU P.Γ Q ∩ subBd P.Δ =
      graphDrawingVertexSet P.Γ x ∪ graphDrawingVertexSet P.Γ y)
    (havoid : Disjoint P.Δ₀ (graphDrawingSubgraphU P.Γ Q)) :
    Nonempty (CuffChordCut P Q x y) := by
  classical
  let F := graphDrawingSubgraphU P.Γ Q
  have hx : x ∈ V(N.G) := hQ.le.vertexSet_mono hQ.left_mem
  have hy : y ∈ V(N.G) := hQ.le.vertexSet_mono hQ.right_mem
  let p := (P.Γ.iso.vertexEquiv ⟨x, hx⟩).val
  let q := (P.Γ.iso.vertexEquiv ⟨y, hy⟩).val
  have hpts : graphDrawingVertexSet P.Γ x ∪ graphDrawingVertexSet P.Γ y = {p, q} := by
    rw [graphDrawingVertexSet_eq_singleton P.Γ hx, graphDrawingVertexSet_eq_singleton P.Γ hy]
    ext z
    simp only [mem_union, mem_singleton_iff, mem_insert_iff, p, q]
  have hcap' : F ∩ discBd P.Δ = {p, q} := by
    rw [← subBd_eq_discBd_plane P.isClosedDisc_Δ, hcap, hpts]
  have hF := (graphDrawingSubgraphU_subset_U P.Γ Q).trans (P.U_subset.trans sdiff_subset)
  obtain ⟨hl, hpq⟩ := isLineWithEnds_graphDrawingSubgraphU P.Γ hQ hxy
  obtain ⟨A, B, D, D', -, harcs, hD, hD', hU, hI, hb, hb', hcomp⟩ :=
    disc_iArc P.Δ F p q P.isClosedDisc_Δ hF hpq hl hcap'
  have hsides := chord_sides hU hI hcomp
  have hin : P.Δ₀ ⊆ P.Δ \ F := fun z hz => ⟨P.Δ₀_subset_Δ hz, Set.disjoint_left.mp havoid hz⟩
  have assemble (A D D' : Set EuclideanPlane) (hD : IsClosedDisc D) (hD' : IsClosedDisc D')
      (hU : D ∪ D' = P.Δ) (hI : D ∩ D' = F) (hA : A ∈ componentsIn (discBd P.Δ \ {p, q}))
      (hb : discBd D = A ∪ F) (hSides : IsArcSides P.Δ F ∅ ∅ (D \ F) (D' \ F))
      (hkeep : P.Δ₀ ⊆ D \ F) : Nonempty (CuffChordCut P Q x y) := by
    obtain ⟨G₁, G₂, hsep, hcut, hQ₁, hvs, _, hv₁, hv₂, he₁, he₂⟩ :=
      exists_separation_of_sides P.Γ (P.U_subset.trans sdiff_subset) hQ.le hSides
    have hDΔ : D ⊆ P.Δ := hU ▸ subset_union_left
    have hFD : F ⊆ D := hI ▸ inter_subset_left
    have hFD' : F ⊆ D' := hI ▸ inter_subset_right
    have hdraw₁ : graphDrawingSubgraphU P.Γ G₁ ⊆ D := by
      rintro z (hz | hz)
      · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hz
        rcases hv₁ v hv with h | h
        · exact hFD (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ h hzv)
        · exact (h hzv).1
      · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
        rcases he₁ e he with h | h
        · exact hFD (Or.inr (mem_iUnion₂.mpr ⟨e, h, hze⟩))
        · exact closure_minimal (h.trans sdiff_subset) hD.isCompact.isClosed hze
    have hdraw₂ : graphDrawingSubgraphU P.Γ G₂ ⊆ D' := by
      rintro z (hz | hz)
      · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hz
        rcases hv₂ v hv with h | h
        · exact hFD' (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ h hzv)
        · exact (h hzv).1
      · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
        exact closure_minimal ((he₂ e he).trans sdiff_subset) hD'.isCompact.isClosed hze
    have hΩ₀ : N.Ω₀.bar ⊆ V(G₁) := by
      intro v hv
      have hvg := N.bar₀_subset hv
      exact hvs v hvg (((P.mem_bd_Δ₀_iff v hvg).mpr hv).trans
        ((subBd_eq_discBd_plane h₀).symm ▸ (Surface.discBd_subset P.Δ₀).trans hkeep))
    let pt (v : V) : EuclideanPlane := if hv : v ∈ V(N.G) then
      (P.Γ.iso.vertexEquiv ⟨v, hv⟩).val else 0
    have hpt (v : V) (hv : v ∈ V(N.G)) : graphDrawingVertexSet P.Γ v = {pt v} := by
      rw [graphDrawingVertexSet_eq_singleton P.Γ hv]
      simp only [pt, hv, ↓reduceDIte]
    let X := V(G₁) ∩ {v | pt v ∈ subBd D}
    have hbd : subBd D = A ∪ F := (subBd_eq_discBd_plane hD).trans hb
    have hQX : V(Q) ⊆ X := by
      intro v hv
      have hvG₁ := hQ₁.vertexSet_mono hv
      refine ⟨hvG₁, ?_⟩
      rw [mem_ofPred_eq, hbd]
      have hmem := graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv
      rw [hpt _ (hsep.1.vertexSet_mono hvG₁), singleton_subset_iff] at hmem
      exact Or.inr hmem
    obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo hD
    obtain ⟨Ω, hΩ, hag⟩ := exists_cyclicPerm_agrees_of_injOn φ pt
      (N.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)) ⟨x, hQX hQ.left_mem⟩
      (fun u hu v hv he => graphDrawingVertexSet_inj P.Γ (x := pt u)
        (by rw [hpt _ (hsep.1.vertexSet_mono hu.1)]; rfl)
        (by rw [hpt _ (hsep.1.vertexSet_mono hv.1), ← he]; rfl))
      (fun v hv => hv.2)
    change Ω.bar = X at hΩ
    have hbif (v : V) (hv : v ∈ V(G₁)) :
        graphDrawingVertexSet P.Γ v ⊆ subBd D ↔ v ∈ Ω.bar := by
      rw [hpt _ (hsep.1.vertexSet_mono hv), singleton_subset_iff, hΩ]
      exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    let N₁ : Neighborhood V E := ⟨G₁, Ω, N.Ω₀,
      N.finite_V.subset hsep.1.vertexSet_mono, N.finite_E.subset hsep.1.edgeSet_mono,
      hΩ ▸ inter_subset_left, hΩ₀⟩
    have hag' : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ := by
      refine ⟨fun v hv => (hbif v ((hΩ ▸ hv : v ∈ X).1)).mpr hv, ?_⟩
      intro u v w hc
      obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc'⟩ := hag.2 u v w hc
      have hver (z : V) (hz : z ∈ ([u, v, w] : List V)) : z ∈ V(N.G) :=
        hsep.1.vertexSet_mono (hΩ ▸ hc.2.1 z hz : z ∈ X).1
      refine ⟨a, b, c, hab, hbc, hca, ?_, ?_, ?_⟩
      · rw [hpt u (hver u (by simp)), ha]; rfl
      · rw [hpt v (hver v (by simp)), hb]; rfl
      · rw [hpt w (hver w (by simp)), hc']; rfl
    obtain ⟨P₁, hΔ, hΔ₀, hvert, hdraw⟩ := P.exists_of_le (N' := N₁) hsep.1 hD
      (hkeep.trans sdiff_subset)
      (fun z hz => ⟨hdraw₁ hz, (P.U_subset (graphDrawingSubgraphU_subset_U P.Γ _ hz)).2⟩)
      hbif (fun v hv => P.mem_bd_Δ₀_iff v (hsep.1.vertexSet_mono hv))
      ⟨φ, hφ, hag'⟩ P.agrees_Δ₀
    refine ⟨⟨N₁, P₁, G₂, D', hD', hsep, hcut, hQ₁, rfl, hΔ₀, hΔ ▸ hDΔ, hΔ ▸ hU,
      hΔ ▸ hI, ?_, hvert, hdraw, hdraw₂, A, ?_, hΔ ▸ hbd, ?_⟩⟩
    · intro K hK h₀K hKΔ hKF
      rw [hΔ]
      have hKsub : K ⊆ P.Δ \ F := fun z hz => ⟨hKΔ hz, Set.disjoint_left.mp hKF hz⟩
      rcases hSides.conn K hKsub hK.isPathConnected.isConnected.isPreconnected with h | h
      · exact h.trans sdiff_subset
      · obtain ⟨z, hz⟩ := h₀.isPathConnected.nonempty
        exact (Set.disjoint_left.mp hSides.disj (hkeep hz) (h (h₀K hz))).elim
    · rw [subBd_eq_discBd_plane P.isClosedDisc_Δ, hpts]
      exact hA
    · change Ω.bar = V(Q) ∪ (V(G₁) ∩ N.Ω.bar)
      ext v
      constructor
      · intro hv
        have hv₁ := (hΩ ▸ hv : v ∈ X).1
        have hvN := hsep.1.vertexSet_mono hv₁
        have hvm := (hΩ ▸ hv : v ∈ X).2
        rw [hbd] at hvm
        rcases hvm with h | h
        · right
          refine ⟨hv₁, (P.mem_bd_Δ_iff v hvN).mp ?_⟩
          rw [hpt _ hvN, singleton_subset_iff, subBd_eq_discBd_plane P.isClosedDisc_Δ]
          obtain ⟨a, _, rfl⟩ := hA
          exact (connectedComponentIn_subset _ _ h).1
        · left
          apply mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU P.Γ hQ.le hvN
          rwa [hpt _ hvN, singleton_subset_iff]
      · rintro (hv | ⟨hv, hvΩ⟩)
        · exact hΩ.symm ▸ hQX hv
        · apply (hbif v hv).mp
          exact (subset_inter (fun z hz => hdraw₁
            (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv hz))
            ((P.mem_bd_Δ_iff v (hsep.1.vertexSet_mono hv)).mpr hvΩ)).trans
            (inter_subBd_subset_subBd hDΔ)
  rcases hsides.conn _ hin h₀.isPathConnected.isConnected.isPreconnected with h | h
  · exact assemble A D D' hD hD' hU hI (harcs ▸ Or.inl rfl) hb hsides h
  · have hU' := (union_comm D' D).trans hU
    have hI' := (inter_comm D' D).trans hI
    exact assemble B D' D hD' hD hU' hI' (harcs ▸ Or.inr rfl) hb'
      (chord_sides hU' hI' (hcomp.trans (pair_comm _ _))) h

/-- Any nest with ring discs disjoint from the chord remains a nest on
the retained side, in the same drawing. -/
theorem CuffChordCut.retains_nest {V E : Type} {N : Neighborhood V E} {P : Presentation N}
    {Q : Graph V E} {x y : V} (B : CuffChordCut P Q x y)
    {m : ℕ} {C : Fin m → Graph V E} {D : Fin m → Set EuclideanPlane}
    (hC : ∀ i, IsGraphCircuit N.G (C i)) (hd : Pairwise (fun i j => Disjoint V(C i) V(C j)))
    (hD : ∀ i, IsClosedDisc (D i) ∧ subBd (D i) = graphDrawingSubgraphU P.Γ (C i))
    (hDs : ∀ i, P.Δ₀ ⊆ D i ∧ D i ⊆ P.Δ) (hm : Monotone D)
    (ha : ∀ i, Disjoint (D i) (graphDrawingSubgraphU P.Γ Q)) :
    B.retained.IsNest B.retainedPresentation C := by
  have hDj (i : Fin m) := B.retains_disc (hD i).1 (hDs i).1 (hDs i).2 (ha i)
  have hC₁ (i : Fin m) : C i ≤ B.retained.G := by
    apply IsGraphSeparation.le_left_of_disjoint B.separation (hC i).1
    rw [Set.disjoint_left]
    intro v hv hv'
    have hmem := graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv
    rw [← (hD i).2] at hmem
    have hmem₁ := hmem.trans (GM09.subBd_subset_of_isClosed (hD i).1.isCompact.isClosed)
    have hvN := (hC i).1.vertexSet_mono hv
    let z := (P.Γ.iso.vertexEquiv ⟨v, hvN⟩).val
    have hz : z ∈ graphDrawingVertexSet P.Γ v := by
      rw [graphDrawingVertexSet_eq_singleton P.Γ hvN]; rfl
    exact Set.disjoint_left.mp (ha i) (hmem₁ hz) (B.outer_inter ▸
      ⟨hDj i (hmem₁ hz), B.discarded_drawing
        (graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv' hz)⟩)
  refine ⟨fun i => ⟨hC₁ i, (hC i).2⟩, hd, D,
    fun i => ⟨(hD i).1, (hD i).2.trans (B.retained_drawing _ (hC₁ i)).symm⟩,
    fun i => ⟨B.inner_disc ▸ (hDs i).1, hDj i⟩, hm⟩

/-- Extend the chord separation across the core of the original society. -/
theorem CuffChordCut.compose {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    {P : Presentation N} {Q : Graph V E} {x y : V} (B : CuffChordCut P Q x y)
    (hcomp : S.IsComposition S₀ N) :
    ∃ T : Society V E, T.IsComposition S₀ B.retained ∧ T.Ω = B.retained.Ω ∧
      IsGraphSeparation S.G T.G B.discarded ∧ V(T.G) ∩ V(B.discarded) = V(Q) := by
  let A := B.retained.G
  have h := hcomp.1.1
  have hA : A ≤ S.G := B.separation.1.trans h.2.1
  have hbar : S₀.Ω.bar ⊆ V(A) := by
    rw [← hcomp.2.2.1, ← B.inner_order]
    exact B.retained.bar₀_subset
  have h₀ : V(S₀.G) ∩ V(A) = S₀.Ω.bar := by
    refine subset_antisymm ?_ (subset_inter S₀.bar_subset hbar)
    exact (inter_subset_inter_right _ B.separation.1.vertexSet_mono).trans hcomp.2.2.2.symm.subset
  let H := subgraphUnion S.G A S₀.G
  have hH : H ≤ S.G := subgraphUnion_le hA h.1
  let T : Society V E := ⟨H, B.retained.Ω, S.finite_V.subset hH.vertexSet_mono,
    S.finite_E.subset hH.edgeSet_mono, B.retained.bar_subset.trans subset_union_left⟩
  have hT : T.IsComposition S₀ B.retained := by
    refine ⟨⟨⟨le_subgraphUnion_right hA h.1, le_subgraphUnion_left hA h.1,
      union_comm _ _, ?_, h.2.2.2.2.mono_right B.separation.1.edgeSet_mono⟩,
      B.retained.bar_subset⟩, rfl, B.inner_order.trans hcomp.2.2.1, h₀.symm⟩
    rw [edgeSet_subgraphUnion hA h.1, union_comm]
  have hbarN : N.Ω₀.bar ⊆ V(A) := B.inner_order ▸ B.retained.bar₀_subset
  obtain ⟨hsep, hi⟩ := hcomp.isGraphSeparation_union (IsGraphSeparation.symm B.separation) hbarN
  refine ⟨T, hT, rfl, IsGraphSeparation.symm hsep, ?_⟩
  change V(H) ∩ V(B.discarded) = V(Q)
  rw [inter_comm, hi, inter_comm, B.interface]

/-- The clockwise order of common outer vertices survives a chord cut. -/
theorem CuffChordCut.clockwise_common {V E : Type} {N : Neighborhood V E} {P : Presentation N}
    {Q : Graph V E} {x y : V} (B : CuffChordCut P Q x y) {u v w : V}
    (hu : u ∈ B.retained.Ω.bar) (hv : v ∈ B.retained.Ω.bar) (hw : w ∈ B.retained.Ω.bar)
    (hc : N.Ω.IsClockwise3 u v w) : B.retained.Ω.IsClockwise3 u v w := by
  obtain ⟨hn₁, hn₂, hn₃, _, _, _, _⟩ := N.Ω.isClockwise3_iff.mp hc
  rcases B.retained.Ω.isClockwise3_trichotomy hu hv hw hn₁ hn₂ hn₃ with h | h
  · exact h.1
  obtain ⟨φ, hφ, ha⟩ := P.agrees_Δ
  obtain ⟨ψ, hψ, hb⟩ := B.retainedPresentation.agrees_Δ
  obtain ⟨a, b, c, hab, hbc, hca, hpa, hpb, hpc⟩ := ha.2 u v w hc
  obtain ⟨a', c', b', hac', hcb', hba', hqa, hqc, hqb⟩ := hb.2 u w v h.1
  have same {z : V} (hz : z ∈ B.retained.Ω.bar) {p q : EuclideanPlane}
      (hp : p ∈ graphDrawingVertexSet B.retainedPresentation.Γ z)
      (hq : q ∈ graphDrawingVertexSet P.Γ z) : p = q := by
    rw [B.retained_vertex _ (B.retained.bar_subset hz)] at hp
    exact hp.2.symm.trans hq.2
  have hcy := order_of_nested_euclideanPlane B.retainedPresentation.isClosedDisc_Δ
    P.isClosedDisc_Δ B.outer_subset rfl rfl hψ hφ
    (circleCyclic_exp_of_lt hac' hcb' hba') (same hu hqa hpa) (same hw hqc hpc) (same hv hqb hpb)
  exact (not_circleCyclic_both (circleCyclic_exp_of_lt hab hbc hca) hcy).elim

private theorem same_arc_of_clockwise {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    {s t u v : V} (hu : N.Ω.IsClockwise3 s u t) (hv : N.Ω.IsClockwise3 s v t)
    {a b c d : EuclideanPlane} (ha : a ∈ graphDrawingVertexSet P.Γ s)
    (hb : b ∈ graphDrawingVertexSet P.Γ t) (hc : c ∈ graphDrawingVertexSet P.Γ u)
    (hd : d ∈ graphDrawingVertexSet P.Γ v) :
    ∃ I : Set EuclideanPlane, I ⊆ subBd P.Δ \ {a, b} ∧ IsPreconnected I ∧ c ∈ I ∧ d ∈ I := by
  obtain ⟨φ, _, hag⟩ := P.agrees_Δ
  obtain ⟨x, y, z, hxy, hyz, hzx, hx, hy, hz⟩ := hag.2 s u t hu
  obtain ⟨x', y', z', hxy', hyz', hzx', hx', hy', hz'⟩ := hag.2 s v t hv
  have eq {z : V} {p q : EuclideanPlane} (hp : p ∈ graphDrawingVertexSet P.Γ z)
      (hq : q ∈ graphDrawingVertexSet P.Γ z) : p = q := hp.2.symm.trans hq.2
  have hae : a ∈ subBd P.Δ := (eq hx ha) ▸ (φ (Circle.exp x)).property
  have hbe : b ∈ subBd P.Δ := (eq hz hb) ▸ (φ (Circle.exp z)).property
  have hab : a ≠ b := fun e => (N.Ω.isClockwise3_iff.mp hu).2.1
    (graphDrawingVertexSet_inj P.Γ ha (e.symm ▸ hb))
  obtain ⟨I, J, hI, _, _, hU, hmem, _, _, _⟩ := exists_open_arcs φ hae hbe hab
  exact ⟨I, hU ▸ subset_union_left, hI,
    eq hy hc ▸ hmem x y z hxy hyz hzx (eq hx ha) (eq hz hb),
    eq hy' hd ▸ hmem x' y' z' hxy' hyz' hzx' (eq hx' ha) (eq hz' hb)⟩

private theorem clockwise_of_cuff_line {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    {s t u v : V} (hc : N.Ω.IsClockwise3 s t v) (hu : u ∈ N.Ω.bar)
    (husu : s ≠ u) (hutu : u ≠ t) {L : Set EuclideanPlane} {a b c d : EuclideanPlane}
    (ha : a ∈ graphDrawingVertexSet P.Γ s) (hb : b ∈ graphDrawingVertexSet P.Γ t)
    (hcu : c ∈ graphDrawingVertexSet P.Γ u) (hd : d ∈ graphDrawingVertexSet P.Γ v)
    (hL : IsLineWithEnds L a b) (hsub : L ⊆ subBd P.Δ) (hcin : c ∈ L) (hdout : d ∉ L) :
    N.Ω.IsClockwise3 s u t := by
  have hs := hc.2.1 s (by simp)
  have ht := hc.2.1 t (by simp)
  have hst := (N.Ω.isClockwise3_iff.mp hc).1
  rcases N.Ω.isClockwise3_trichotomy hs hu ht husu hst hutu with h | h
  · exact h.1
  obtain ⟨I, hI, hIc, hcI, hdI⟩ := same_arc_of_clockwise P
    (N.Ω.isClockwise3_rotate h.1) (N.Ω.isClockwise3_rotate hc) hb ha hcu hd
  have hline := cuff_line_sdiff_ends_mem_componentsIn ⟨P.agrees_Δ.choose⟩ hL.symm hsub
  obtain ⟨e, _, he⟩ := hline
  have hcl : c ∈ L \ {b, a} := by
    refine ⟨hcin, ?_⟩
    intro h
    rcases h with h | h
    · exact hutu (graphDrawingVertexSet_inj P.Γ hcu (h.symm ▸ hb))
    · exact husu (graphDrawingVertexSet_inj P.Γ ha (h ▸ hcu))
  have hce : c ∈ connectedComponentIn (subBd P.Δ \ {b, a}) e := he ▸ hcl
  have hId := hIc.subset_connectedComponentIn hcI hI hdI
  rw [← connectedComponentIn_eq hce, he] at hId
  exact (hdout hId.1).elim

/-- The clockwise order on a subpath of the chord is determined by any
marked point outside that subpath. -/
theorem CuffChordCut.clockwise_of_subchord {V E : Type} {N : Neighborhood V E} {P : Presentation N}
    {Q : Graph V E} {x y : V} (B : CuffChordCut P Q x y) {K : Graph V E} {s t u v : V}
    (hKQ : K ≤ Q) (hK : IsGraphPathWithEnds N.G K s t) (hu : u ∈ V(K))
    (husu : s ≠ u) (hutu : u ≠ t) (hvk : v ∉ V(K))
    (hc : B.retained.Ω.IsClockwise3 s t v) : B.retained.Ω.IsClockwise3 s u t := by
  let P₁ := B.retainedPresentation
  have hK₁ : K ≤ B.retained.G := hKQ.trans B.chord_le
  have hK' : IsGraphPathWithEnds B.retained.G K s t := ⟨hK₁, hK.2⟩
  have hst := (B.retained.Ω.isClockwise3_iff.mp hc).1
  obtain ⟨hL, _⟩ := isLineWithEnds_graphDrawingSubgraphU P₁.Γ hK' hst
  have hv := B.retained.bar_subset (hc.2.1 v (by simp))
  have hg {z : V} (hz : z ∈ V(B.retained.G)) : (P₁.Γ.iso.vertexEquiv ⟨z, hz⟩).val ∈
      graphDrawingVertexSet P₁.Γ z := by
    rw [graphDrawingVertexSet_eq_singleton P₁.Γ hz]; rfl
  apply clockwise_of_cuff_line P₁ hc
    (B.boundary_vertices ▸ Or.inl (hKQ.vertexSet_mono hu)) husu hutu
    (hg (hK₁.vertexSet_mono hK.left_mem)) (hg (hK₁.vertexSet_mono hK.right_mem))
    (hg (hK₁.vertexSet_mono hu)) (hg hv) hL
  · rw [B.retained_drawing _ hK₁, B.outer_boundary]
    exact (graphDrawingSubgraphU_mono P.Γ hKQ).trans subset_union_right
  · exact graphDrawingVertexSet_subset_subgraphU_of_mem P₁.Γ hu (hg _)
  · exact Set.disjoint_left.mp (disjoint_graphDrawingVertexSet_subgraphU P₁.Γ hK₁ hv hvk) (hg hv)

/-- A path with at most its final vertex in the interface stays on the
retained side if it has an edge or vertex outside the discarded side. -/
theorem path_le_left_of_chord_separation {V E : Type} {G A B R : Graph V E} {s t : V}
    (hsep : IsGraphSeparation G A B) (hR : IsGraphPathWithEnds G R s t)
    (hRint : V(R) ∩ (V(A) ∩ V(B)) ⊆ {t}) (hB : ¬ R ≤ B) : R ≤ A := by
  have hcover : ∀ z ∈ V(R), z ∈ V(A) ∪ V(B) := by
    rw [hsep.2.2.1]
    exact hR.le.vertexSet_mono
  have hav (ht : t ∉ V(A) ∩ V(B)) : Disjoint V(R) (V(A) ∩ V(B)) := by
    rw [Set.disjoint_left]
    intro z hz hzi
    exact ht (hRint ⟨hz, hzi⟩ ▸ hzi)
  have hsA : s ∈ V(A) := by
    by_contra hs
    have hsB := (hcover s hR.left_mem).resolve_left hs
    by_cases htB : t ∈ V(B)
    · exact hB (IsGraphPathWithEnds.le_right_of_inter_subset hsep hR hRint hsB htB)
    · exact htB (Society.connected_subset_right_of_avoids_inter hsep hR.le hR.isGraphConnected
        (hav (fun h => htB h.2)) ⟨s, hR.left_mem, hsB⟩ hR.right_mem).1
  have htA : t ∈ V(A) := by
    by_contra ht
    have hdis : Disjoint V(R) (V(B) ∩ V(A)) :=
      inter_comm V(B) V(A) ▸ hav (fun h => ht h.1)
    exact ht (Society.connected_subset_right_of_avoids_inter (IsGraphSeparation.symm hsep)
      hR.le hR.isGraphConnected
      hdis ⟨s, hR.left_mem, hsA⟩ hR.right_mem).1
  exact IsGraphPathWithEnds.le_right_of_inter_subset (IsGraphSeparation.symm hsep) hR
    (inter_comm V(B) V(A) ▸ hRint) hsA htA

end Paper2.ExtLinkages
