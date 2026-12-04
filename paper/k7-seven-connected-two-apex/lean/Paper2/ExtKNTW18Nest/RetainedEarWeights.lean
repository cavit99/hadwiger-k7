module

public import Paper2.ExtKNTW18Nest.EarConvexity
public import Paper2.ExtKNTW18Nest.WeightedCut
import GraphMinor.GM07.Section46DiscApproach
import GraphMinor.GM09.Lawns
import GraphMinor.GM09.Section2c

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18Leaps

/-- With only two boundary feet, put the whole graph at the first foot
and extend only the second foot's occurrence to its own slot. -/
theorem two_foot_arcs {V E : Type} (G : Graph V E) (u v : V) :
    ∃ a : BoundaryArcs V 1, a.CoversEdges G ∧ 0 ∈ a.slots u ∧ 1 ∈ a.slots v ∧
      ∀ j, (a.traversers V(G) j).ncard ≤ 1 := by
  classical
  let a : BoundaryArcs V 1 := ⟨fun _ => 0, fun w => if w = v then 1 else 0⟩
  have hfirst (w : V) : 0 ∈ a.slots w := by
    simp [BoundaryArcs.slots, a, arcSlots]
  refine ⟨a, fun _ _ => ⟨0, fun _ _ => hfirst _⟩, hfirst u, ?_, ?_⟩
  · simp [BoundaryArcs.slots, a, arcSlots]
  · intro j
    have hsub : a.traversers V(G) j ⊆ {v} := by
      rintro w ⟨_, hw⟩
      by_contra h
      have hwv : w ≠ v := h
      simp [BoundaryArcs.gaps, a, arcGaps, hwv] at hw
    exact (ncard_le_ncard hsub (finite_singleton v)).trans (ncard_singleton v).le

private theorem near_endpoint_of_subline
    {A J : Set EuclideanPlane} {x y v : EuclideanPlane}
    (hA : IsLineWithEnds A x y) (hJ : IsLineWithEnds J x v) (hJA : J ⊆ A) (hxv : x ≠ v) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ A ⊆ J := by
  obtain ⟨a, ha₀, _⟩ := hA
  obtain ⟨b, hb₀, hb₁⟩ := hJ
  let g (t : unitInterval) : EuclideanPlane := (a t).val
  let f (t : unitInterval) : unitInterval := a.symm ⟨(b t).val, hJA (b t).property⟩
  have hf : Continuous f := a.symm.continuous.comp
    ((continuous_subtype_val.comp b.continuous).subtype_mk _)
  have hg : Continuous g := continuous_subtype_val.comp a.continuous
  have hgf (t : unitInterval) : g (f t) = (b t).val :=
    congrArg Subtype.val (a.apply_symm_apply _)
  have hf₀ : f 0 = 0 := a.injective (Subtype.ext ((hgf 0).trans (hb₀.trans ha₀.symm)))
  have hf₁ : 0 < f 1 := lt_of_le_of_ne unitInterval.nonneg' fun h =>
    hxv (ha₀.symm.trans ((congrArg g h).trans ((hgf 1).trans hb₁)))
  let W := (g '' Ici (f 1))ᶜ
  have hI : Ici (f 1) = Icc (f 1) 1 :=
    subset_antisymm (fun _ h => ⟨h, unitInterval.le_one'⟩) inter_subset_left
  have hW : IsOpen W := ((hI.symm ▸ isCompact_Icc).image hg).isClosed.isOpen_compl
  have hxW : x ∈ W := by
    rintro ⟨t, ht, he⟩
    have h₀ : t = 0 := a.injective (Subtype.ext (he.trans ha₀.symm))
    exact hf₁.not_ge (h₀ ▸ ht)
  refine ⟨W, hW, hxW, ?_⟩
  rintro p ⟨hp, hpA⟩
  let t := a.symm ⟨p, hpA⟩
  have hpt : g t = p := congrArg Subtype.val (a.apply_symm_apply ⟨p, hpA⟩)
  have htt : t < f 1 := lt_of_not_ge fun h => hp ⟨t, h, hpt⟩
  have hc : IsPreconnected (range f) := (isConnected_range hf).isPreconnected
  obtain ⟨z, hz⟩ := hc.ordConnected.out (show (0 : unitInterval) ∈ range f from ⟨0, hf₀⟩)
    (mem_range_self (1 : unitInterval)) (show t ∈ Icc 0 (f 1) from ⟨unitInterval.nonneg', htt.le⟩)
  exact hpt ▸ hz ▸ (hgf z).symm ▸ (b z).property

private theorem not_both_sides_near_common_boundary
    {L R W : Set EuclideanPlane} (hL : IsClosedDisc L) (hR : IsClosedDisc R)
    (hW : IsOpen W) {x : EuclideanPlane} (hxW : x ∈ W) (hxL : x ∈ L)
    (hshared : W ∩ discBd R ⊆ discBd L)
    (hin : x ∈ closure (interior L ∩ interior R))
    (hout : x ∈ closure (interior L \ R)) : False := by
  let e := Classical.choice hL
  let x' : L := ⟨x, hxL⟩
  obtain ⟨A, hA, hxA, hAW, hAc⟩ := GM07.closed_disc_connected_approach e x'
    (Subtype.val ⁻¹' W) (hW.preimage continuous_subtype_val) hxW
  obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.mp hA
  let U := U₀ ∩ W
  have hU : IsOpen U := hU₀.inter hW
  have hxU : x ∈ U := ⟨hxA, hxW⟩
  have hUi : IsPreconnected (U ∩ interior L) := by
    have himg : Subtype.val '' ((Subtype.val ⁻¹' U₀ : Set L) ∩ (bd L)ᶜ) = U ∩ interior L := by
      rw [interior_eq_discInt_plane hL]
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        exact ⟨⟨hw, hAW hw⟩, w.property, fun ⟨v, hv, he⟩ => hw' (Subtype.ext he ▸ hv)⟩
      · rintro ⟨hz, hzL, hzb⟩
        exact ⟨⟨z, hzL⟩, ⟨hz.1, fun hb => hzb (mem_image_of_mem Subtype.val hb)⟩, rfl⟩
    exact himg ▸ hAc.image Subtype.val continuous_subtype_val.continuousOn
  have hmiss : Disjoint (U ∩ interior L) (discBd R) := by
    refine Set.disjoint_left.mpr fun z hz hzR => ?_
    exact (interior_eq_discInt_plane hL ▸ hz.2 : z ∈ discInt L).2 (hshared ⟨hz.1.2, hzR⟩)
  obtain ⟨a, haU, haL, haR⟩ := mem_closure_iff.mp hin U hU hxU
  obtain ⟨b, hbU, hbL, hbR⟩ := mem_closure_iff.mp hout U hU hxU
  rcases subset_interior_or_compl hR hUi hmiss with h | h
  · exact hbR (interior_subset (h ⟨hbU, hbL⟩))
  · exact h ⟨haU, haL⟩ (interior_subset haR)

/-- A counted edge of the target ring cannot occupy the first or last
old-bank gap of a retained exterior ear. At either end the edge and the
new bank would make the ear lie on opposite sides of a common boundary. -/
theorem retained_ear_old_edge_at_end_not_counted
    {V E : Type} {G : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) (hfeet : {x i, y i} ⊆ Γ.drawing.V)
    {e : E} {u v : V} (he : G.IsLink e u v) (huv : u ≠ v)
    (heu : vertexPt Γ u ∈ ({x i, y i} : Set EuclideanPlane))
    (heA : graphDrawingEdgeSet Γ e ⊆ A i) (heR : graphDrawingEdgeSet Γ e ⊆ discBd R) :
    ¬ ∀ z ∈ graphDrawingEdgeSet Γ e, ∃ W, IsOpen W ∧ z ∈ W ∧ W ∩ D = W ∩ R := by
  intro hscore
  let H := F.ear i hi
  let z := vertexPt Γ u
  let J := closure (graphDrawingEdgeSet Γ e)
  have hJ := isLine_closure_of_isLink Γ he huv
  have hJA : J ⊆ A i := closure_minimal heA H.lineA.isCompact.isClosed
  obtain ⟨M, hM, _, hcover⟩ := exists_complement_line hR.isOArc_discBd H.line H.ne (hc i hi)
  have heM : graphDrawingEdgeSet Γ e ⊆ M := by
    intro p hp
    refine (hcover ▸ heR hp : p ∈ c i ∪ M).resolve_left fun h => ?_
    exact edgeSet_disjoint_V Γ he.edge_mem hp (hfeet
      (H.inter_c ⟨h, discBd_subset _ (H.A_subset (heA hp))⟩))
  have hJM : J ⊆ M := closure_minimal heM hM.isCompact.isClosed
  have hne : z ≠ vertexPt Γ v := fun heq => huv (vertexPt_injOn Γ he.left_mem he.right_mem heq)
  obtain ⟨W, hW, hzW, hWJ⟩ :
      ∃ W, IsOpen W ∧ z ∈ W ∧ W ∩ M ⊆ J := by
    rcases heu with h | h
    · exact near_endpoint_of_subline (h.symm ▸ hM) hJ hJM hne
    · exact near_endpoint_of_subline (h.symm ▸ hM.symm) hJ hJM hne
  have hshared : W ∩ discBd R ⊆ discBd (L i) := by
    rintro p ⟨hpW, hpR⟩
    rcases (hcover ▸ hpR : p ∈ c i ∪ M) with h | h
    · exact H.bdL ▸ Or.inr h
    · exact H.bdL ▸ Or.inl (hJA (hWJ ⟨hpW, h⟩))
  have hzL : z ∈ L i := H.A_subset_L (hJA hJ.left_mem)
  apply not_both_sides_near_common_boundary H.disc hR hW hzW hzL hshared
  · have hzc : z ∈ c i := by
      change vertexPt Γ u ∈ c i
      rcases heu with h | h
      · exact h.symm ▸ H.line.left_mem
      · exact h.symm ▸ H.line.right_mem
    apply mem_closure_iff.mpr
    intro V hV hzV
    obtain ⟨p, hpV, hp⟩ := mem_closure_iff.mp (H.line.subset_closure_diff hzc) V hV hzV
    obtain ⟨U, hU, hpU, hEq⟩ := ear_agrees_with_ring_near_bank F hD hR hRc hc hi hp
    have hpL := H.c_subset_L hp.1
    obtain ⟨w, hw, hwL⟩ := mem_closure_iff.mp
      ((closure_interior_of_isClosedDisc H.disc).symm ▸ hpL) (V ∩ U) (hV.inter hU) ⟨hpV, hpU⟩
    have hWin : U ∩ interior (L i) ⊆ R := fun a ha =>
      (hEq ▸ (show a ∈ U ∩ (D ∪ ⋃ j ∈ I, L j) from
        ⟨ha.1, EarFamily.L_subset_union hi (interior_subset ha.2)⟩)).2
    exact ⟨w, hw.1, hwL, mem_interior.mpr
      ⟨U ∩ interior (L i), hWin, hU.inter isOpen_interior, hw.2, hwL⟩⟩
  · apply mem_closure_iff.mpr
    intro V hV hzV
    obtain ⟨p, hpV, hp⟩ := mem_closure_iff.mp hJ.left_mem V hV hzV
    obtain ⟨U, hU, hpU, hEq⟩ := hscore p hp
    have hpL := H.A_subset_L (heA hp)
    obtain ⟨w, hw, hwL⟩ := mem_closure_iff.mp
      ((closure_interior_of_isClosedDisc H.disc).symm ▸ hpL) (V ∩ U) (hV.inter hU) ⟨hpV, hpU⟩
    refine ⟨w, hw.1, hwL, fun hwR => ?_⟩
    exact Set.disjoint_left.mp H.disjoint_interior hwL (hEq.symm ▸ ⟨hw.2, hwR⟩ : w ∈ U ∩ D).2

private theorem drawing_avoids_cut_except_last
    {V E : Type} {G : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hnD : IsNormal Γ D) {Q : Graph V E} {u v : V}
    (hQ : IsGraphPathWithEnds G Q u v) (hQL : graphDrawingSubgraphU Γ Q ⊆ L)
    (havoid : ∀ w ∈ V(Q), w ≠ v → vertexPt Γ w ∉ D) :
    Disjoint D (graphDrawingSubgraphU Γ Q \ {vertexPt Γ v}) := by
  refine Set.disjoint_left.mpr fun z hzD hzQ => ?_
  rcases mem_subgraphU_cases Γ hQ.le hzQ.1 with ⟨w, hw, rfl⟩ | ⟨e, he, hz, _⟩
  · exact havoid w hw (fun hwv => hzQ.2 (hwv ▸ mem_singleton _)) hzD
  · have hzA : z ∈ A := H.L_inter ▸ ⟨hQL hzQ.1, hzD⟩
    have hzB : z ∈ frontier D := (frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset hzA
    have heBd := hnD e (hQ.le.edgeSet_mono he) ⟨z, hz, hzB⟩
    obtain ⟨a, b, hl⟩ := Q.exists_isLink_of_mem_edgeSet he
    have hl' := hl.mono hQ.le
    have hcl := closure_minimal (heBd.trans H.disc₀.isCompact.isClosed.frontier_subset)
      H.disc₀.isCompact.isClosed
    have haD := hcl (graphDrawingVertexSet_subset_closure_edge Γ hl'
      ((mem_vertexSet_iff Γ hl'.left_mem).mpr rfl))
    have hbD := hcl (graphDrawingVertexSet_subset_closure_edge Γ hl'.symm
      ((mem_vertexSet_iff Γ hl'.right_mem).mpr rfl))
    have ha : a = v := Classical.byContradiction fun ha => havoid a hl.left_mem ha haD
    have hb : b = v := Classical.byContradiction fun hb => havoid b hl.right_mem hb hbD
    exact hQ.not_isLoopAt he v (by simpa only [ha, hb] using hl')

/-- A bridge from an internal new-bank foot of a retained ear can meet
an old-bank foot only inside the target ring. It would otherwise give a
chord with its open part disjoint from the old cut. -/
theorem retained_ear_no_through_path_to_rim_or_outside
    {V E : Type} {G : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hnD : IsNormal Γ D) (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {C P Q : Graph V E} (hC : C ≤ G) (hP : P ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hcP : c i = graphDrawingSubgraphU Γ P)
    (hconv : ∀ {J : Graph V E} {a b : V}, IsGraphPathWithEnds G J a b → a ≠ b →
      V(J) ∩ V(C) = {a, b} → Disjoint E(J) E(C) → graphDrawingSubgraphU Γ J ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ J \ {vertexPt Γ a, vertexPt Γ b}) → False)
    {u v : V} (hQ : IsGraphPathWithEnds G Q u v) (huv : u ≠ v)
    (hu : vertexPt Γ u ∈ c i \ {x i, y i}) (hv : vertexPt Γ v ∉ interior R)
    (hQL : graphDrawingSubgraphU Γ Q ⊆ L i)
    (havoid : ∀ w ∈ V(Q), w ≠ v → vertexPt Γ w ∉ D) :
    ¬ Disjoint E(Q) E(P) := by
  intro hQP
  let H := F.ear i hi
  have huC : u ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC (hQ.le.vertexSet_mono hQ.left_mem)
    (hbd ▸ hc i hi hu.1)
  obtain ⟨U, hU, huU, hUeq⟩ := ear_agrees_with_ring_near_bank F hD hR hRc hc hi hu
  have hinside {J : Graph V E} {z : V} (hJ : IsGraphPathWithEnds G J u z)
      (huz : u ≠ z) (hJL : graphDrawingSubgraphU Γ J ⊆ L i)
      (hJR : Disjoint (graphDrawingSubgraphU Γ J \ {vertexPt Γ u, vertexPt Γ z}) (discBd R)) :
      graphDrawingSubgraphU Γ J ⊆ R := by
    obtain ⟨hline, _⟩ := isLineWithEnds_graphDrawingSubgraphU Γ hJ huz
    rw [vertexEquiv_eq_vertexPt, vertexEquiv_eq_vertexPt] at hline
    obtain ⟨w, hwU, hw⟩ := mem_closure_iff.mp (hline.subset_closure_diff hline.left_mem) U hU huU
    have hwR : w ∈ R := (hUeq ▸ (show w ∈ U ∩ (D ∪ ⋃ j ∈ I, L j) from
      ⟨hwU, EarFamily.L_subset_union hi (hJL hw.1)⟩)).2
    rcases subset_interior_or_compl hR hline.isPreconnected_diff hJR with h | h
    · exact hline.subset_closure_diff.trans (closure_minimal (h.trans interior_subset) hR.isCompact.isClosed)
    · exact (h hw hwR).elim
  have hfirst : (V(Q) ∩ (V(C) \ {u})).Nonempty := by
    by_contra hnone
    have hQV : V(Q) ∩ V(C) = {u} :=
      subset_antisymm (fun z hz => of_not_not fun h => hnone ⟨z, hz.1, hz.2, h⟩)
        (singleton_subset_iff.mpr ⟨hQ.left_mem, huC⟩)
    have hQE : Disjoint E(Q) E(C) := by
      refine Set.disjoint_left.mpr fun e heQ heC => ?_
      obtain ⟨a, b, hl⟩ := Q.exists_isLink_of_mem_edgeSet heQ
      have hlG := hl.mono hQ.le
      have hlC := (hC.isLink_iff heC).mpr hlG
      have ha : a ∈ ({u} : Set V) := hQV ▸ ⟨hl.left_mem, hlC.left_mem⟩
      have hb : b ∈ ({u} : Set V) := hQV ▸ ⟨hl.right_mem, hlC.right_mem⟩
      exact hQ.not_isLoopAt heQ u (by simpa only [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb] using hlG)
    have hinter : graphDrawingSubgraphU Γ Q ∩ discBd R = {vertexPt Γ u} := by
      rw [hbd, graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ.le hC hQE, hQV,
        biUnion_singleton, vertexSet_eq_vertexPt Γ (hQ.le.vertexSet_mono hQ.left_mem)]
    have hoff : Disjoint (graphDrawingSubgraphU Γ Q \ {vertexPt Γ u, vertexPt Γ v}) (discBd R) :=
      Set.disjoint_left.mpr fun w hw hb => by
        have he : w ∈ ({vertexPt Γ u} : Set EuclideanPlane) := hinter ▸ ⟨hw.1, hb⟩
        exact hw.2 (Or.inl (mem_singleton_iff.mp he))
    have hvQ := vertexPt_mem_subgraphU Γ hQ.right_mem hQ.le
    apply hv
    rw [interior_eq_discInt_plane hR]
    refine ⟨hinside hQ huv hQL hoff hvQ, fun hb => ?_⟩
    have he : vertexPt Γ v ∈ ({vertexPt Γ u} : Set EuclideanPlane) := hinter ▸ ⟨hvQ, hb⟩
    exact huv (vertexPt_injOn Γ (hQ.le.vertexSet_mono hQ.left_mem)
      (hQ.le.vertexSet_mono hQ.right_mem) (mem_singleton_iff.mp he).symm)
  obtain ⟨z, hz, Q', hQQ', hQ', hV, hlast⟩ := hQ.exists_first_hit hfirst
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
    refine Set.disjoint_left.mpr fun e heQ heC => ?_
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
  have hInter : graphDrawingSubgraphU Γ Q' ∩ discBd R = {vertexPt Γ u, vertexPt Γ z} := by
    rw [hbd, graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ'G.le hC hE, hV', biUnion_insert,
      biUnion_singleton, vertexSet_eq_vertexPt Γ (hQ'G.le.vertexSet_mono hQ'.left_mem),
      vertexSet_eq_vertexPt Γ (hQ'G.le.vertexSet_mono hQ'.right_mem), singleton_union]
  have hoff : Disjoint (graphDrawingSubgraphU Γ Q' \ {vertexPt Γ u, vertexPt Γ z}) (discBd R) :=
    Set.disjoint_left.mpr fun _ hp hb => hp.2 (hInter ▸ ⟨hp.1, hb⟩)
  apply hconv hQ'G huz hV' hE (hinside hQ'G huz
    ((graphDrawingSubgraphU_mono Γ hQQ').trans hQL) hoff)
  have hQD := drawing_avoids_cut_except_last Γ H hnD hQ hQL havoid
  refine Set.disjoint_left.mpr fun w hwD hw => ?_
  have hwQ := graphDrawingSubgraphU_mono Γ hQQ' hw.1
  have hwv : w = vertexPt Γ v := by
    by_contra h
    exact Set.disjoint_left.mp hQD hwD ⟨hwQ, h⟩
  have hvQ' := mem_vertexSet_of_vertexPt_mem Γ hQ'G.le (hQ.le.vertexSet_mono hQ.right_mem) (hwv ▸ hw.1)
  exact hw.2 (Or.inr (hwv.trans (congrArg (vertexPt Γ) (hlast hvQ')).symm))

/-- An old-bank gap has weight below the target ring if at least one
of its feet lies strictly inside that ring or is a common bank end. -/
theorem ringWeight_le_of_retained_ear_bank_foot {V E : Type} {N : Neighborhood V E}
    (P : Presentation N) {s : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {ι : Type*} {D : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) {i : Fin s}
    (hRc : R i ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd (R i))
    {j : ι} (hj : j ∈ I) (hfeet : {x j, y j} ⊆ P.Γ.drawing.V)
    {u v : V} (hpos : vertexPt P.Γ u ∈ interior (R i) ∪ {x j, y j})
    (hbank : ∀ e, N.G.IsLink e u v → graphDrawingEdgeSet P.Γ e ⊆ frontier D →
      graphDrawingEdgeSet P.Γ e ⊆ A j) :
    ringWeight P C R D s(u, v) ≤ i.val := by
  classical
  unfold ringWeight
  apply Finset.sup_le
  intro k hk
  obtain ⟨a, b, e, hab, heq, he, hf, hside⟩ := (Finset.mem_filter.mp hk).2
  have hlink : (C k).IsLink e u v := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  have hne : u ≠ v := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  have huR : vertexPt P.Γ u ∈ discBd (R k) :=
    (hbd k).symm ▸ vertexPt_mem_subgraphU P.Γ hlink.left_mem (hC k)
  have hnR : vertexPt P.Γ u ∉ interior (R k) :=
    fun h => (interior_eq_discInt_plane (hR k) ▸ h : vertexPt P.Γ u ∈ discInt (R k)).2 huR
  by_contra! hn
  have hik : i ≤ k := Nat.le_of_lt_succ hn
  rcases hpos with hpos | hpos
  · rcases lt_or_eq_of_le hik with h | rfl
    · exact hnR (hnest _ _ h (interior_subset hpos))
    · exact hnR hpos
  · have he₀ : vertexPt P.Γ u ∈ c j := by
      rcases hpos with h | h
      · exact h.symm ▸ (F.ear j hj).line.left_mem
      · exact h.symm ▸ (F.ear j hj).line.right_mem
    rcases lt_or_eq_of_le hik with h | rfl
    · exact hnR (hnest _ _ h (discBd_subset _ (hc j hj he₀)))
    · exact retained_ear_old_edge_at_end_not_counted P.Γ F hD (hR i) hRc hc hj hfeet
        (hlink.mono (hC i)) hne hpos (hbank e (hlink.mono (hC i)) hf)
        ((hbd i).symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ hlink.edge_mem) hside

/-- The gap selected by a retained-ear schedule has smaller weight
than the target ring. Its left foot is either a common end or the old
foot of a through bridge, except when the charge clamps to the last gap. -/
theorem ringWeight_le_of_retained_ear_charge {V E : Type} {N : Neighborhood V E}
    (P : Presentation N) {s : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {ι : Type*} {D : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hnD : IsNormal P.Γ D)
    {i : Fin s} (hRc : R i ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd (R i))
    {j : ι} (hj : j ∈ I) (hfeet : {x j, y j} ⊆ P.Γ.drawing.V)
    {Qbank : Graph V E} (hQbank : Qbank ≤ N.G)
    (hcQ : c j = graphDrawingSubgraphU P.Γ Qbank)
    (hconv : ∀ {Q : Graph V E} {a b : V}, IsGraphPathWithEnds N.G Q a b → a ≠ b →
      V(Q) ∩ V(C i) = {a, b} → Disjoint E(Q) E(C i) → graphDrawingSubgraphU P.Γ Q ⊆ R i →
      Disjoint D (graphDrawingSubgraphU P.Γ Q \ {vertexPt P.Γ a, vertexPt P.Γ b}) → False)
    {p q tail : ℕ} (hp : 0 < p) (t : Fin (p + tail + 1) → V) (r : Fin (q + 1) → V)
    (htA : ∀ k : Fin (p + 1), vertexPt P.Γ (t (bankIndex tail k)) ∈ A j)
    (ht₀ : vertexPt P.Γ (t 0) ∈ ({x j, y j} : Set EuclideanPlane))
    (htL : vertexPt P.Γ (t (bankIndex tail (Fin.last p))) ∈ ({x j, y j} : Set EuclideanPlane))
    (hr : ∀ k : Fin (q + 1), k ≠ 0 → k ≠ Fin.last q → vertexPt P.Γ (r k) ∈ c j \ {x j, y j})
    (hbank : ∀ l : Fin (p + tail + 1), l.val < p → ∀ e, N.G.IsLink e (t l) (t (l + 1)) →
      graphDrawingEdgeSet P.Γ e ⊆ frontier D → graphDrawingEdgeSet P.Γ e ⊆ A j)
    {Ω : CyclicPerm V}
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (L j)})
    {b : Fin (p + 1)} {l : Fin (p + tail + 1)} (hl : l.val = min b.val (p - 1))
    (hprov : b = 0 ∨ ∃ k : Fin (q + 1), ∃ Q : Graph V E, k ≠ 0 ∧ k ≠ Fin.last q ∧
      IsGraphPathWithEnds (graphInDisc P.Γ (L j)) Q (r k) (t (bankIndex tail b)) ∧
      V(Q) ⊆ (V(graphInDisc P.Γ (L j)) \ Ω.bar) ∪ {r k, t (bankIndex tail b)} ∧
      Disjoint E(Q) E(Qbank)) :
    ringWeight P C R D s(t l, t (l + 1)) ≤ i.val := by
  have hlp : l.val < p := hl ▸ (Nat.min_le_right _ _).trans_lt (by omega)
  by_cases hb : b = Fin.last p
  · have hnext : l + 1 = bankIndex tail (Fin.last p) := by
      have hval : l.val + 1 < p + tail + 1 := by omega
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' hval, hl, hb, Fin.val_last]
      change min p (p - 1) + 1 = p
      omega
    rw [Sym2.eq_swap]
    exact ringWeight_le_of_retained_ear_bank_foot P hC hR hbd hnest F hD hRc hc hj hfeet
      (Or.inr (hnext.symm ▸ htL)) (fun e he hf => hbank l hlp e he.symm hf)
  · have heq : l = bankIndex tail b := Fin.ext (by
      have hb' := Fin.val_ne_of_ne hb
      rw [Fin.val_last] at hb'
      have hbl := b.isLt
      change l.val = b.val
      rw [hl, min_eq_left (by omega)])
    apply ringWeight_le_of_retained_ear_bank_foot P hC hR hbd hnest F hD hRc hc hj hfeet
      (hbank := hbank l hlp)
    rcases hprov with hb₀ | ⟨k, Q, hk₀, hkL, hQ, hQV, hE⟩
    · have hzero : l = 0 := heq.trans (hb₀ ▸ rfl)
      exact Or.inr (hzero.symm ▸ ht₀)
    · left
      rw [heq]
      by_contra hv
      let H := F.ear j hj
      let v := t (bankIndex tail b)
      have hu := hr k hk₀ hkL
      have hrD : vertexPt P.Γ (r k) ∉ D := Set.disjoint_left.mp H.disjoint_open hu
      have hvD : vertexPt P.Γ v ∈ D := discBd_subset _ (H.A_subset (htA b))
      have hne : r k ≠ v := fun h => hrD (h.symm ▸ hvD)
      have hG := graphInDisc_le P.Γ (L j)
      have hQL := (graphDrawingSubgraphU_mono P.Γ hQ.le).trans
        (graphInDisc_drawing P.Γ H.disc.isCompact.isClosed)
      have havoid (w : V) (hw : w ∈ V(Q)) (hwv : w ≠ v) : vertexPt P.Γ w ∉ D := by
        rcases hQV hw with h | (rfl | rfl)
        · intro hwD
          have hwG := hG.vertexSet_mono h.1
          have hwL := hQL (vertexPt_mem_subgraphU P.Γ hw (hQ.le.trans hG))
          have hwA : vertexPt P.Γ w ∈ A j := H.L_inter ▸ ⟨hwL, hwD⟩
          exact h.2 (hΩ.symm ▸ ⟨hwG, fun z hz => (mem_vertexSet_iff P.Γ hwG).mp hz ▸
            (frontier_eq_discBd_plane H.disc).symm ▸ H.bdL ▸ Or.inl hwA⟩)
        · exact hrD
        · exact (hwv rfl).elim
      exact retained_ear_no_through_path_to_rim_or_outside P.Γ F hD (hR i) hnD hRc hc hj
        (hC i) hQbank (hbd i) hcQ hconv (hQ.mono hG) hne hu hv hQL havoid hE

end Paper2.ExtKNTW18Nest
