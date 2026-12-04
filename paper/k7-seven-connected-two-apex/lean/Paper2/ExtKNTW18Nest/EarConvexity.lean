module

public import Paper2.ExtKNTW18Nest.EarExpansion
import GraphMinor.GM07.Section46DiscApproach
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

private theorem locally_inside_of_shared_boundary {K R W : Set EuclideanPlane}
    (hK : IsClosedDisc K) (hR : IsClosedDisc R) (hRK : W ∩ R ⊆ K) (hW : IsOpen W)
    (hKR : W ∩ discBd K ⊆ discBd R) (hRB : W ∩ discBd R ⊆ discBd K)
    {p : EuclideanPlane} (hpW : p ∈ W) (hpR : p ∈ discBd R) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ K = U ∩ R := by
  let e := Classical.choice hK
  let p' : K := ⟨p, hRK ⟨hpW, discBd_subset _ hpR⟩⟩
  obtain ⟨A, hA, hpA, hAW, hAc⟩ := GM07.closed_disc_connected_approach e p'
    (Subtype.val ⁻¹' W) (hW.preimage continuous_subtype_val) hpW
  obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.mp hA
  have hU₀W : U₀ ∩ K ⊆ W := fun z hz =>
    hAW (show (⟨z, hz.2⟩ : K) ∈ Subtype.val ⁻¹' U₀ from hz.1)
  let U := U₀ ∩ W
  have hU : IsOpen U := hU₀.inter hW
  have hpU : p ∈ U := ⟨hpA, hpW⟩
  have hUW : U ⊆ W := inter_subset_right
  have hA' : IsPreconnected ((Subtype.val ⁻¹' U : Set K) ∩ (bd K)ᶜ) := by
    convert hAc using 1
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hU₀W ⟨h.1, z.property⟩⟩, h.2⟩⟩
  have hbd (z : K) : z.val ∈ discBd K ↔ z ∈ bd K := by
    constructor
    · rintro ⟨w, hw, he⟩
      exact Subtype.ext he ▸ hw
    · intro hz
      exact mem_image_of_mem Subtype.val hz
  have himg : Subtype.val '' ((Subtype.val ⁻¹' U : Set K) ∩ (bd K)ᶜ) = U ∩ interior K := by
    rw [interior_eq_discInt_plane hK]
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨hw, w.property, fun h => hw' ((hbd w).mp h)⟩
    · rintro ⟨hz, hzK, hzb⟩
      exact ⟨⟨z, hzK⟩, ⟨hz, fun h => hzb ((hbd _).mpr h)⟩, rfl⟩
  have hUi : IsPreconnected (U ∩ interior K) := himg ▸
    hA'.image Subtype.val continuous_subtype_val.continuousOn
  have hmiss : Disjoint (U ∩ interior K) (discBd R) := by
    rw [Set.disjoint_left]
    intro z hz hzR
    have := hRB ⟨hUW hz.1, hzR⟩
    rw [interior_eq_discInt_plane hK] at hz
    exact hz.2.2 this
  have hcl : p ∈ closure (interior R) :=
    (closure_interior_of_isClosedDisc hR).symm ▸ discBd_subset _ hpR
  obtain ⟨z, hzU, hzR⟩ := mem_closure_iff.mp hcl U hU hpU
  have hzK : z ∈ interior K := mem_interior.mpr
    ⟨U ∩ interior R, fun _ hw => hRK ⟨hUW hw.1, interior_subset hw.2⟩, hU.inter isOpen_interior, hzU, hzR⟩
  have hinside : U ∩ interior K ⊆ interior R := by
    rcases subset_interior_or_compl hR hUi hmiss with h | h
    · exact h
    · exact (h ⟨hzU, hzK⟩ (interior_subset hzR)).elim
  refine ⟨U, hU, hpU, subset_antisymm ?_ (fun z hz => ⟨hz.1, hRK ⟨hUW hz.1, hz.2⟩⟩)⟩
  intro z hz
  refine ⟨hz.1, ?_⟩
  by_cases hb : z ∈ discBd K
  · exact discBd_subset _ (hKR ⟨hUW hz.1, hb⟩)
  · exact interior_subset (hinside ⟨hz.1, (interior_eq_discInt_plane hK).symm ▸ ⟨hz.2, hb⟩⟩)

/-- At an interior point of a retained ear's new bank, the enlarged disc
and the ring disc occupy the same local side. The ear itself may extend
outside the ring elsewhere. -/
theorem ear_agrees_with_ring_near_bank {ι : Type*} {D R : Set EuclideanPlane}
    {I : Set ι} {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {p : EuclideanPlane} (hp : p ∈ c i \ {x i, y i}) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ (D ∪ ⋃ j ∈ I, L j) = U ∩ R := by
  obtain ⟨hK, hbd⟩ := F.isClosedDisc_union hD
  have H := F.ear i hi
  obtain ⟨M, hM, hmeet, hcover⟩ :=
    exists_complement_line hR.isOArc_discBd H.line H.ne (hc i hi)
  let W := Dᶜ ∩ Mᶜ
  have hpW : p ∈ W := ⟨Set.disjoint_left.mp H.disjoint_open hp,
    fun h => hp.2 (hmeet ▸ ⟨hp.1, h⟩)⟩
  refine locally_inside_of_shared_boundary hK hR (fun _ h => hRc h.2)
    (hD.isCompact.isClosed.isOpen_compl.inter hM.isCompact.isClosed.isOpen_compl) ?_ ?_ hpW (hc i hi hp.1)
  · rintro z ⟨hzW, hz⟩
    rcases hbd hz with hzD | hzE
    · exact (hzW.1 (discBd_subset _ hzD)).elim
    · obtain ⟨j, hj, hjz⟩ := mem_iUnion₂.mp hzE
      exact hc j hj hjz
  · rintro z ⟨hzW, hz⟩
    have hz' : z ∈ c i ∪ M := hcover ▸ hz
    exact F.c_subset_discBd hD hi (hz'.resolve_right hzW.2)

/-- For an exterior ear contained in a ring disc, the new cut has the
ring's local side along the open new bank. -/
theorem ear_inside_ring_agrees_near_bank {D R L A B c : Set EuclideanPlane}
    {x y : EuclideanPlane} (H : EarData D c L A B x y) (hR : IsClosedDisc R)
    (hLR : L ⊆ R) (hcR : c ⊆ discBd R) {p : EuclideanPlane} (hp : p ∈ c \ {x, y}) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ (D ∪ L) = U ∩ R := by
  obtain ⟨M, hM, hmeet, hcover⟩ := exists_complement_line hR.isOArc_discBd H.line H.ne hcR
  let W := Dᶜ ∩ Mᶜ
  have hpW : p ∈ W := ⟨Set.disjoint_left.mp H.disjoint_open hp,
    fun h => hp.2 (hmeet ▸ ⟨hp.1, h⟩)⟩
  obtain ⟨U, hU, hpU, heq⟩ := locally_inside_of_shared_boundary hR H.disc (fun _ h => hLR h.2)
    (H.disc₀.isCompact.isClosed.isOpen_compl.inter hM.isCompact.isClosed.isOpen_compl)
    (W := W) (fun z hz => H.bdL ▸ Or.inr ((hcover ▸ hz.2 : z ∈ c ∪ M).resolve_right hz.1.2))
    (fun z hz => hcR ((H.bdL ▸ hz.2 : z ∈ A ∪ c).resolve_left
      (fun h => hz.1.1 (discBd_subset _ (H.A_subset h))))) hpW (H.bdL ▸ Or.inr hp.1)
  refine ⟨U ∩ W, hU.inter (H.disc₀.isCompact.isClosed.isOpen_compl.inter
    hM.isCompact.isClosed.isOpen_compl), ⟨hpU, hpW⟩, ?_⟩
  ext z
  exact ⟨fun ⟨hz, hz'⟩ => ⟨hz, (heq.symm ▸ ⟨hz.1, hz'.resolve_left hz.2.1⟩ : z ∈ U ∩ R).2⟩,
    fun ⟨hz, hz'⟩ => ⟨hz, Or.inr (heq ▸ ⟨hz.1, hz'⟩ : z ∈ U ∩ L).2⟩⟩

/-- If an ear lies on the outside of a ring, removing it exposes the
common bank with the ring on the retained side. -/
theorem outside_cap_agrees_near_bank {K R L c A B : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData K A L c B x y) (hR : IsClosedDisc R)
    (hc : c ⊆ discBd R) (hout : interior L ⊆ Rᶜ)
    {p : EuclideanPlane} (hp : p ∈ c \ {x, y}) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ K = U ∩ R := by
  obtain ⟨M, hM, hmeet, hcover⟩ := exists_complement_line hR.isOArc_discBd H.lineA H.ne hc
  have hpK : p ∈ K := discBd_subset _ (H.A_subset hp.1)
  have hpD : p ∈ interior (K ∪ L) := by
    rw [interior_eq_discInt_plane H.discW, discInt, H.bdW]
    refine ⟨Or.inl hpK, ?_⟩
    rintro (h | h)
    · exact hp.2 (H.inter ▸ ⟨hp.1, h⟩)
    · exact hp.2 (H.inter_c ⟨h, hpK⟩)
  let W := interior (K ∪ L) ∩ Mᶜ
  have hpW : p ∈ W := ⟨hpD, fun h => hp.2 (hmeet ▸ ⟨hp.1, h⟩)⟩
  have hcut {z : EuclideanPlane} (hz : z ∈ W ∩ discBd K) : z ∈ c := by
    have hz' : z ∈ c ∪ B := H.union.symm ▸ hz.2
    refine hz'.resolve_right fun h => ?_
    have h' := hz.1.1
    rw [interior_eq_discInt_plane H.discW, discInt, H.bdW] at h'
    exact h'.2 (Or.inl h)
  refine locally_inside_of_shared_boundary H.disc₀ hR (W := W) ?_
    (isOpen_interior.inter hM.isCompact.isClosed.isOpen_compl)
    (fun z hz => hc (hcut hz)) (fun z hz => H.A_subset ((hcover ▸ hz.2 : z ∈ c ∪ M).resolve_right hz.1.2))
    hpW (hc hp.1)
  rintro z ⟨hzW, hzR⟩
  rcases interior_subset hzW.1 with h | hzL
  · exact h
  have hzbd : z ∈ discBd L := by
    rw [← frontier_eq_discBd_plane H.disc, H.disc.isCompact.isClosed.frontier_eq]
    exact ⟨hzL, fun h => hout h hzR⟩
  rcases (H.bdL ▸ hzbd : z ∈ c ∪ A) with h | h
  · exact discBd_subset _ (H.A_subset h)
  · have h' := hzW.1
    rw [interior_eq_discInt_plane H.discW, discInt, H.bdW] at h'
    exact (h'.2 (Or.inr h)).elim

/-- The retained disc is the closure of the old disc minus the cap.
Removing only the open cap keeps its old exterior bank. -/
theorem ear_remainder_eq_closure {K L c A B : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData K A L c B x y) : closure ((K ∪ L) \ L) = K := by
  have hsub : (K ∪ L) \ L ⊆ K := fun _ h => h.1.resolve_right h.2
  refine subset_antisymm (closure_minimal hsub H.disc₀.isCompact.isClosed) ?_
  have hkeep : interior K ⊆ (K ∪ L) \ L := by
    intro z hz
    refine ⟨Or.inl (interior_subset hz), fun hzL => ?_⟩
    have hzc : z ∈ c := H.L_inter ▸ ⟨hzL, interior_subset hz⟩
    rw [interior_eq_discInt_plane H.disc₀] at hz
    exact hz.2 (H.A_subset hzc)
  calc
    K = closure (interior K) := (closure_interior_of_isClosedDisc H.disc₀).symm
    _ ⊆ closure ((K ∪ L) \ L) := closure_mono hkeep

/-- Removing the interior of a cap contained in the ring disc leaves
the opposite local side along the exposed bank. -/
theorem no_side_agreement_after_removing_inner_cap {K R L : Set EuclideanPlane}
    (hL : IsClosedDisc L) (hLR : L ⊆ R) (hdisj : Disjoint (interior L) K)
    {p : EuclideanPlane} (hp : p ∈ L) :
    ¬ ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ K = U ∩ R := by
  rintro ⟨U, hU, hpU, heq⟩
  obtain ⟨x, hxU, hxL⟩ := mem_closure_iff.mp
    ((closure_interior_of_isClosedDisc hL).symm ▸ hp) U hU hpU
  exact Set.disjoint_left.mp hdisj hxL
    (heq.symm ▸ (show x ∈ U ∩ R from ⟨hxU, hLR (interior_subset hxL)⟩)).2

variable {V E : Type} {G : Graph V E}

/-- Both ring edges incident with an internal bank foot belong to the
ring subpath drawn along the bank. -/
theorem edge_mem_bank_of_inc_interior (Γ : GraphDrawing G EuclideanPlane)
    {R c : Set EuclideanPlane} (hR : IsClosedDisc R) {x y : EuclideanPlane}
    (hline : IsLineWithEnds c x y) (hxy : x ≠ y) {C B : Graph V E} (hC : C ≤ G) (hB : B ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hc : c = graphDrawingSubgraphU Γ B)
    (hcR : c ⊆ discBd R) {u v : V} {e : E} (hl : C.IsLink e u v)
    (hu : vertexPt Γ u ∈ c \ {x, y}) : e ∈ E(B) := by
  obtain ⟨M, hM, hmeet, hcover⟩ := exists_complement_line hR.isOArc_discBd hline hxy hcR
  have huv := hl.mono hC
  have hucl : vertexPt Γ u ∈ closure (graphDrawingEdgeSet Γ e) :=
    graphDrawingVertexSet_subset_closure_edge Γ huv ((mem_vertexSet_iff Γ huv.left_mem).mpr rfl)
  obtain ⟨z, hzM, hze⟩ := mem_closure_iff.mp hucl _ hM.isCompact.isClosed.isOpen_compl
    (fun h => hu.2 (hmeet ▸ ⟨hu.1, h⟩))
  have hzC : z ∈ graphDrawingSubgraphU Γ C :=
    Or.inr (mem_iUnion₂.mpr ⟨e, hl.edge_mem, subset_closure hze⟩)
  have hzc : z ∈ c := (show z ∈ c ∪ M from hcover ▸ (hbd ▸ hzC)).resolve_right hzM
  rcases mem_subgraphU_cases Γ hB (hc ▸ hzc) with ⟨w, hw, rfl⟩ | ⟨f, hf, hzf, _⟩
  · exact (edgeSet_disjoint_V Γ huv.edge_mem hze (vertexPt_mem_V Γ (hB.vertexSet_mono hw))).elim
  · have heq := eq_of_mem_edgeSet Γ huv.edge_mem (hB.edgeSet_mono hf) hze hzf
    exact heq ▸ hf

private theorem avoid_old_disc_of_avoid_vertices (Γ : GraphDrawing G EuclideanPlane)
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData D c L A B x y) (hnD : IsNormal Γ D) {Q : Graph V E} (hQ : Q ≤ G)
    (hQL : graphDrawingSubgraphU Γ Q ⊆ L) (havoid : ∀ w ∈ V(Q), vertexPt Γ w ∉ D) :
    Disjoint D (graphDrawingSubgraphU Γ Q) := by
  rw [Set.disjoint_left]
  intro z hzD hzQ
  rcases mem_subgraphU_cases Γ hQ hzQ with ⟨w, hw, rfl⟩ | ⟨e, he, hze, _⟩
  · exact havoid w hw hzD
  · have hzA : z ∈ A := H.L_inter ▸ (show z ∈ L ∩ D from ⟨hQL hzQ, hzD⟩)
    have hzB : z ∈ frontier D := (frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset hzA
    have heBd := hnD e (hQ.edgeSet_mono he) ⟨z, hze, hzB⟩
    obtain ⟨u, v, hl⟩ := Q.exists_isLink_of_mem_edgeSet he
    have hl' := hl.mono hQ
    have hu := graphDrawingVertexSet_subset_closure_edge Γ hl'
      ((mem_vertexSet_iff Γ hl'.left_mem).mpr rfl)
    exact havoid u hl.left_mem (closure_minimal
      (heBd.trans (frontier_subset_iff_isClosed.mpr H.disc₀.isCompact.isClosed)) H.disc₀.isCompact.isClosed hu)

/-- A retained ear cannot have a path between two internal new-bank feet
off the bank, when the ring forbids chords disjoint from the old disc's
protected sets. The first return to the full ring can be off the new bank. -/
theorem no_chord_in_retained_ear (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hnD : IsNormal Γ D) (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {C P Q : Graph V E} (hC : C ≤ G) (hP : P ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hcP : c i = graphDrawingSubgraphU Γ P)
    (hconv : ∀ {H : Graph V E} {a b : V}, IsGraphPathWithEnds G H a b → a ≠ b →
      V(H) ∩ V(C) = {a, b} → Disjoint E(H) E(C) → graphDrawingSubgraphU Γ H ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ H) → False)
    {u v : V} (hQ : IsGraphPathWithEnds G Q u v) (huv : u ≠ v)
    (hu : vertexPt Γ u ∈ c i \ {x i, y i}) (hv : vertexPt Γ v ∈ c i)
    (hQL : graphDrawingSubgraphU Γ Q ⊆ L i) (havoid : ∀ w ∈ V(Q), vertexPt Γ w ∉ D) :
    ¬ Disjoint E(Q) E(P) := by
  intro hQP
  let H := F.ear i hi
  have huC : u ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC (hQ.le.vertexSet_mono hQ.left_mem)
    (hbd ▸ hc i hi hu.1)
  have hvC : v ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC (hQ.le.vertexSet_mono hQ.right_mem)
    (hbd ▸ hc i hi hv)
  obtain ⟨z, hz, Q', hQQ', hQ', hV, _⟩ := hQ.exists_first_hit
    (show (V(Q) ∩ (V(C) \ {u})).Nonempty from ⟨v, hQ.right_mem, hvC, huv.symm⟩)
  have huz : u ≠ z := fun h => hz.2.2 (mem_singleton_iff.mpr h.symm)
  have hQ'G := hQ'.mono hQ.le
  have hV' : V(Q') ∩ V(C) = {u, z} := by
    ext w
    constructor
    · rintro ⟨hw, hwC⟩
      by_cases h : w = u
      · exact Or.inl h
      · exact Or.inr (hV ▸ (show w ∈ V(Q') ∩ (V(C) \ {u}) from ⟨hw, hwC, h⟩))
    · rintro (rfl | rfl)
      · exact ⟨hQ'.left_mem, huC⟩
      · exact ⟨hQ'.right_mem, hz.2.1⟩
  have hE : Disjoint E(Q') E(C) := by
    rw [Set.disjoint_left]
    intro e heQ heC
    obtain ⟨a, b, he⟩ := Q'.exists_isLink_of_mem_edgeSet heQ
    have heG := he.mono hQ'G.le
    have heC := (hC.isLink_iff heC).mpr heG
    have ha : a ∈ ({u, z} : Set V) := hV' ▸ ⟨he.left_mem, heC.left_mem⟩
    have hb : b ∈ ({u, z} : Set V) := hV' ▸ ⟨he.right_mem, heC.right_mem⟩
    have hab : a ≠ b := fun h => hQ'G.not_isLoopAt heQ a (h.symm ▸ heG)
    have hel : C.IsLink e u z := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact heC
      · exact heC.symm
      · exact (hab rfl).elim
    exact Set.disjoint_left.mp hQP (hQQ'.edgeSet_mono heQ)
      (edge_mem_bank_of_inc_interior Γ hR H.line H.ne hC hP hbd hcP (hc i hi) hel hu)
  have hQ'D : Disjoint D (graphDrawingSubgraphU Γ Q') :=
    (avoid_old_disc_of_avoid_vertices Γ H hnD hQ.le hQL havoid).mono_right
      (graphDrawingSubgraphU_mono Γ hQQ')
  have hInter : graphDrawingSubgraphU Γ Q' ∩ discBd R = {vertexPt Γ u, vertexPt Γ z} := by
    rw [hbd, graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ'G.le hC hE, hV', biUnion_insert,
      biUnion_singleton, vertexSet_eq_vertexPt Γ (hQ'G.le.vertexSet_mono hQ'.left_mem),
      vertexSet_eq_vertexPt Γ (hQ'G.le.vertexSet_mono hQ'.right_mem), singleton_union]
  obtain ⟨hline, _⟩ := isLineWithEnds_graphDrawingSubgraphU Γ hQ'G huz
  rw [vertexEquiv_eq_vertexPt, vertexEquiv_eq_vertexPt] at hline
  obtain ⟨U, hU, huU, hUeq⟩ := ear_agrees_with_ring_near_bank F hD hR hRc hc hi hu
  obtain ⟨w, hwU, hw⟩ := mem_closure_iff.mp (hline.subset_closure_diff hline.left_mem) U hU huU
  have hQ'K : graphDrawingSubgraphU Γ Q' ⊆ D ∪ ⋃ j ∈ I, L j :=
    (graphDrawingSubgraphU_mono Γ hQQ').trans (hQL.trans (EarFamily.L_subset_union hi))
  have hwR : w ∈ R := (hUeq ▸ ⟨hwU, hQ'K hw.1⟩ : w ∈ U ∩ R).2
  have hoff : Disjoint (graphDrawingSubgraphU Γ Q' \ {vertexPt Γ u, vertexPt Γ z}) (discBd R) :=
    Set.disjoint_left.mpr fun _ hp hb => hp.2 (hInter ▸ ⟨hp.1, hb⟩)
  have hQR : graphDrawingSubgraphU Γ Q' ⊆ R := by
    rcases subset_interior_or_compl hR hline.isPreconnected_diff hoff with h | h
    · exact hline.subset_closure_diff.trans (closure_minimal (h.trans interior_subset) hR.isCompact.isClosed)
    · exact (h hw hwR).elim
  exact hconv hQ'G huz hV' hE hQR hQ'D

end Paper2.ExtKNTW18Nest
