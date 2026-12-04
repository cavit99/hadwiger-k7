module

public import Paper2.ExtKNTW18Nest.EarExpansion
import GraphMinor.GM09.Lawns
import GraphMinor.GM08.Section6
import GraphMinor.Surface.Circle

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

/-- A circuit disc is normal in the full drawing. -/
theorem normal_of_circuit_boundary (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : C ≤ G) {R : Set EuclideanPlane} (hR : IsClosedDisc R)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) : IsNormal Γ R := by
  rintro e he ⟨z, hze, hz⟩
  rw [frontier_eq_discBd_plane hR, hbd] at hz ⊢
  rcases mem_subgraphU_cases Γ hC hz with ⟨v, hv, rfl⟩ | ⟨f, hf, hzf, _⟩
  · exact (edgeSet_disjoint_V Γ he hze (vertexPt_mem_V Γ (hC.vertexSet_mono hv))).elim
  · exact graphDrawingEdgeSet_subset_subgraphU_of_mem Γ
      ((eq_of_mem_edgeSet Γ he (hC.edgeSet_mono hf) hze hzf).symm ▸ hf)

private theorem circuit_vertex_inc {C : Graph V E} (hC : IsGraphCircuit G C) {v : V}
    (hv : v ∈ V(C)) : ∃ e, C.Inc e v := by
  have walk_inc {a b : V} (W : GraphWalk C a b) (hW : 0 < W.length) (hvW : v ∈ W.support) :
      ∃ e, C.Inc e v := by
    induction W with
    | nil => simp at hW
    | @cons a w b e he W ih =>
      rw [GraphWalk.support_cons, List.mem_cons] at hvW
      rcases hvW with rfl | hvW
      · exact ⟨e, he.inc_left⟩
      cases W with
      | nil =>
        simp only [GraphWalk.support_nil, List.mem_singleton] at hvW
        exact ⟨e, hvW.symm ▸ he.inc_right⟩
      | cons hf U => exact ih (by simp) hvW
  obtain ⟨_, _, W, _, hW, hV, _⟩ := hC
  exact walk_inc W hW (show v ∈ {z | z ∈ W.support} from hV ▸ hv)

/-- If a circuit is missing from a closed set, some open edge of the
circuit is missing as well. -/
theorem exists_circuit_edge_outside (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : IsGraphCircuit G C) {D : Set EuclideanPlane} (hD : IsClosed D)
    (hmiss : ¬ graphDrawingSubgraphU Γ C ⊆ D) :
    ∃ e ∈ E(C), ¬ graphDrawingEdgeSet Γ e ⊆ D := by
  by_contra! h
  apply hmiss
  intro z hz
  rcases mem_subgraphU_cases Γ hC.1 hz with ⟨v, hv, rfl⟩ | ⟨e, he, hze, _⟩
  · obtain ⟨e, w, he⟩ := circuit_vertex_inc hC hv
    have hl := he.mono hC.1
    exact closure_minimal (h e he.edge_mem) hD (graphDrawingVertexSet_subset_closure_edge Γ hl
      ((mem_vertexSet_iff Γ hl.left_mem).mpr rfl))
  · exact h e he hze

/-- If a cut with a common interior point contains no edge of the ring,
the entire cut is inside the ring and all contacts are drawn vertices. -/
theorem disc_inside_circuit_of_no_edge (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : IsGraphCircuit G C) {D R : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hn : IsNormal Γ D)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hmeet : (interior D ∩ interior R).Nonempty)
    (hno : ∀ e ∈ E(C), ¬ graphDrawingEdgeSet Γ e ⊆ D) :
    D ⊆ R ∧ D ∩ discBd R ⊆ frontier D ∩ Γ.drawing.V := by
  have hcontact : D ∩ discBd R ⊆ Γ.drawing.V := by
    rintro z ⟨hzD, hzR⟩
    rcases mem_subgraphU_cases Γ hC.1 (hbd ▸ hzR) with ⟨v, hv, rfl⟩ | ⟨e, he, hze, _⟩
    · exact vertexPt_mem_V Γ (hC.1.vertexSet_mono hv)
    · have heD : Disjoint (graphDrawingEdgeSet Γ e) (discBd D) := by
        rw [Set.disjoint_iff_inter_eq_empty, ← frontier_eq_discBd_plane hD]
        exact not_nonempty_iff_eq_empty.mp fun h => hno e he
          ((hn e (hC.1.edgeSet_mono he) h).trans (hD.isCompact.isClosed.frontier_subset))
      rcases subset_interior_or_compl hD
          (graphDrawingEdgeSet_mem Γ (hC.1.edgeSet_mono he)).2.2.1.isConnected.isPreconnected heD with h | h
      · exact (hno e he (h.trans interior_subset)).elim
      · exact (h hze hzD).elim
  have hmiss : Disjoint (interior D) (discBd R) := by
    rw [Set.disjoint_left]
    intro z hzD hzR
    rcases mem_subgraphU_cases Γ hC.1 (hbd ▸ hzR) with ⟨v, hv, rfl⟩ | ⟨_, _, _, heV⟩
    · obtain ⟨e, _, hel⟩ := circuit_vertex_inc hC hv
      have hl := hel.mono hC.1
      have hcl : vertexPt Γ v ∈ closure (graphDrawingEdgeSet Γ e) :=
        graphDrawingVertexSet_subset_closure_edge Γ hl ((mem_vertexSet_iff Γ hl.left_mem).mpr rfl)
      obtain ⟨p, hpD, hp⟩ := mem_closure_iff.mp hcl _ isOpen_interior hzD
      exact edgeSet_disjoint_V Γ hl.edge_mem hp (hcontact ⟨interior_subset hpD,
        hbd.symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem Γ hel.edge_mem hp⟩)
    · exact heV (hcontact ⟨interior_subset hzD, hzR⟩)
  have hconn : IsPreconnected (interior D) := by
    rw [interior_eq_discInt_plane hD]
    exact hD.isPreconnected_discInt
  have hinside : interior D ⊆ interior R := by
    rcases subset_interior_or_compl hR hconn hmiss with h | h
    · exact h
    · obtain ⟨z, hzD, hzR⟩ := hmeet
      exact (h hzD (interior_subset hzR)).elim
  refine ⟨?_, fun z hz => ⟨?_, hcontact hz⟩⟩
  · rw [← closure_interior_of_isClosedDisc hD]
    exact closure_minimal (hinside.trans interior_subset) hR.isCompact.isClosed
  · rw [hD.isCompact.isClosed.frontier_eq]
    exact ⟨hz.1, fun hzD => Set.disjoint_left.mp hmiss hzD hz.2⟩

private theorem closure_outside_cut (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hn : IsNormal Γ D) :
    closure (Γ.drawing.U \ D) ∩ D ⊆ frontier D ∩ Γ.drawing.V := by
  let F := {A ∈ Γ.drawing.E | (A \ D).Nonempty}
  have hside {A : Set EuclideanPlane} (hA : A ∈ F) : A ⊆ Dᶜ := by
    let e := Γ.iso.edgeEquiv.symm ⟨A, hA.1⟩
    have he : graphDrawingEdgeSet Γ e.val = A := by
      rw [graphDrawingEdgeSet_eq Γ e.property]
      exact congrArg Subtype.val (Γ.iso.edgeEquiv.apply_symm_apply ⟨A, hA.1⟩)
    have hmiss : Disjoint A (discBd D) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra h
      have hmeet : (graphDrawingEdgeSet Γ e.val ∩ frontier D).Nonempty := by
        rw [he, frontier_eq_discBd_plane hD]
        exact Set.nonempty_iff_ne_empty.mpr h
      have hsub := hn e.val e.property hmeet
      obtain ⟨z, hz, hzD⟩ := hA.2
      exact hzD (frontier_subset_iff_isClosed.mpr hD.isCompact.isClosed (hsub (he.symm ▸ hz)))
    rcases subset_interior_or_compl hD hA.1.2.2.1.isConnected.isPreconnected hmiss with h | h
    · obtain ⟨z, hz, hzD⟩ := hA.2
      exact (hzD (interior_subset (h hz))).elim
    · exact h
  have hsub : Γ.drawing.U \ D ⊆ Γ.drawing.V ∪ ⋃ A ∈ F, closure A := by
    rintro z ⟨hz, hzD⟩
    by_cases h : z ∈ Γ.drawing.V
    · exact Or.inl h
    · obtain ⟨A, hA, hzA⟩ := exists_edge_of_mem' hz h
      exact Or.inr (mem_iUnion₂.mpr ⟨A, ⟨hA, z, hzA, hzD⟩, subset_closure hzA⟩)
  have hclosed : IsClosed (Γ.drawing.V ∪ ⋃ A ∈ F, closure A) :=
    Γ.drawing.finite_V.isClosed.union
      ((Γ.drawing.finite_edges.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure)
  rintro z ⟨hz, hzD⟩
  have hzfr : z ∈ frontier D := by
    rw [hD.isCompact.isClosed.frontier_eq]
    have h : z ∈ closure Dᶜ := closure_mono (fun _ h => h.2) hz
    rw [closure_compl] at h
    exact ⟨hzD, h⟩
  refine ⟨hzfr, ?_⟩
  rcases closure_minimal hsub hclosed hz with h | h
  · exact h
  obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.mp h
  by_contra hnV
  exact hside hA ((Γ.drawing.closure_diff_V hA.1).subset ⟨hzA, hnV⟩) hzD

/-- If a normal disc contains a ring edge but misses part of another,
there are two distinct vertex contacts. In particular the exterior-arc
construction does not need transversality at the contacts. -/
theorem two_contacts_of_mixed_circuit (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : C ≤ G) {D R : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hn : IsNormal Γ D)
    (hbd : discBd R = graphDrawingSubgraphU Γ C)
    (hin : ∃ e ∈ E(C), graphDrawingEdgeSet Γ e ⊆ D)
    (hout : ∃ e ∈ E(C), ¬ graphDrawingEdgeSet Γ e ⊆ D) :
    ∃ x y, x ≠ y ∧
      x ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V) ∧
      y ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V) := by
  let T := frontier D ∩ Γ.drawing.V
  have hf : (discBd R ∩ T).Finite := Γ.drawing.finite_V.subset fun _ hz => hz.2.2
  by_contra! h
  have hsmall : (discBd R ∩ T).ncard ≤ 1 :=
    ncard_le_one hf |>.mpr fun x hx y hy => by
      by_contra hne
      exact h x y hne hx hy
  have hconn := GM08.isPreconnected_oArc_sdiff_of_ncard_le_one hR.isOArc_discBd hf hsmall
  have hdraw : discBd R ⊆ Γ.drawing.U := hbd.symm ▸ subgraphU_subset_U Γ hC
  have hcover : discBd R \ T ⊆ D ∪ closure (Γ.drawing.U \ D) := by
    rintro z ⟨hz, _⟩
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · exact Or.inr (subset_closure ⟨hdraw hz, hzD⟩)
  obtain ⟨e, he, heD⟩ := hin
  obtain ⟨x, hx⟩ := (graphDrawingEdgeSet_mem Γ (hC.edgeSet_mono he)).2.2.1.isConnected.nonempty
  obtain ⟨f, hfC, hfD⟩ := hout
  obtain ⟨y, hy, hyD⟩ := not_subset.mp hfD
  have hpoint {w : E} (hw : w ∈ E(C)) {z : EuclideanPlane} (hz : z ∈ graphDrawingEdgeSet Γ w) :
      z ∈ discBd R \ T := ⟨hbd.symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem Γ hw hz,
        fun hzT => edgeSet_disjoint_V Γ (hC.edgeSet_mono hw) hz hzT.2⟩
  obtain ⟨z, hz, hzD, hzOut⟩ := (isPreconnected_closed_iff.mp hconn)
    D (closure (Γ.drawing.U \ D)) hD.isCompact.isClosed isClosed_closure hcover
    ⟨x, hpoint he hx, heD hx⟩ ⟨y, hpoint hfC hy, subset_closure ⟨hdraw (hpoint hfC hy).1, hyD⟩⟩
  exact hz.2 (closure_outside_cut Γ hD hn ⟨hzOut, hzD⟩)

/-- The image of a closed circular arc under an injective continuous
map is a line with its two marked ends. -/
theorem isLineWithEnds_image_circle_arc {f : Circle → EuclideanPlane}
    (hf : Continuous f) (hi : Function.Injective f) {a b : Circle} (hab : a ≠ b) :
    IsLineWithEnds (f '' circleOpenArc a b ∪ {f a, f b}) (f a) (f b) := by
  have hEq : f '' circleOpenArc a b ∪ {f a, f b} = range (f ∘ Circle.path a b) := by
    ext x
    constructor
    · rintro (⟨_, ⟨t, _, rfl⟩, rfl⟩ | (rfl | hx))
      · exact ⟨t, rfl⟩
      · exact ⟨0, by simp⟩
      · rw [mem_singleton_iff.mp hx]
        exact ⟨1, by simp⟩
    · rintro ⟨t, rfl⟩
      by_cases ha : t = 0
      · exact Or.inr (by simp [ha])
      by_cases hb : t = 1
      · exact Or.inr (by simp [hb])
      exact Or.inl ⟨_, ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ha,
        unitInterval.lt_one_iff_ne_one.mpr hb⟩, rfl⟩, rfl⟩
  rw [hEq]
  have hemb := (hf.comp (Circle.path a b).continuous).isClosedEmbedding
    (hi.comp (Circle.path_injective_of_ne hab))
  exact ⟨hemb.isEmbedding.toHomeomorph, by simp, by simp⟩

/-- With two distinct drawn vertices where a ring meets the frontier,
its exterior arcs give a finite family of normal exterior bands. The
union retains the whole ring disc in the given drawing. -/
theorem exists_ear_expansion_at_circuit (Γ : GraphDrawing G EuclideanPlane)
    {D R outer : Set EuclideanPlane} (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (ho : IsClosedDisc outer) (hDo : D ⊆ outer) (hRo : R ⊆ outer)
    (hnD : IsNormal Γ D) (hnR : IsNormal Γ R) (hRU : discBd R ⊆ Γ.drawing.U)
    (hcontact : ∃ x y, x ≠ y ∧
      x ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V) ∧
      y ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V)) :
    ∃ (ι : Type) (I : Set ι) (c L A B : ι → Set EuclideanPlane) (x y : ι → EuclideanPlane),
      EarFamily D I c L A B x y ∧
      (∀ i ∈ I, c i ⊆ discBd R ∧ {x i, y i} ⊆ Γ.drawing.V) ∧
      IsClosedDisc (D ∪ ⋃ i ∈ I, L i) ∧ IsNormal Γ (D ∪ ⋃ i ∈ I, L i) ∧
      R ⊆ D ∪ ⋃ i ∈ I, L i ∧ D ∪ ⋃ i ∈ I, L i ⊆ outer := by
  classical
  obtain ⟨φ⟩ := hR.isOArc_discBd
  let f (z : Circle) := (φ z).val
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfi : Function.Injective f := fun _ _ h => φ.injective (Subtype.ext h)
  have hfr : range f = discBd R := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (φ w).2,
      fun hz => ⟨φ.symm ⟨z, hz⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)⟩⟩
  let T := f ⁻¹' (frontier D ∩ Γ.drawing.V)
  have hTfin : T.Finite := (Γ.drawing.finite_V.subset inter_subset_right).preimage hfi.injOn
  obtain ⟨x₀, y₀, hxy, hx, hy⟩ := hcontact
  obtain ⟨a₀, ha₀⟩ := hfr.symm ▸ hx.1
  obtain ⟨b₀, hb₀⟩ := hfr.symm ▸ hy.1
  have haT : a₀ ∈ T := show f a₀ ∈ _ from ha₀.symm ▸ hx.2
  have hbT : b₀ ∈ T := show f b₀ ∈ _ from hb₀.symm ▸ hy.2
  have htwo (i : T) : (T \ {i.val}).Nonempty := by
    by_cases hi : a₀ = i.val
    · refine ⟨b₀, hbT, fun h => hxy ?_⟩
      exact ha₀.symm.trans ((congrArg f (hi.trans (mem_singleton_iff.mp h).symm)).trans hb₀)
    · exact ⟨a₀, haT, fun h => hi (mem_singleton_iff.mp h)⟩
  choose next hnext hmin using fun i : T => exists_min_on_finite hTfin.sdiff (htwo i) (Circle.angleDiff i.val)
  let seg (i : T) := f '' nextSegment T i.val
  have hseg (i : T) : nextSegment T i.val = circleOpenArc i.val (next i) :=
    nextSegment_eq_circleOpenArc_of_min (hnext i) (hmin i)
  have hout {i : T} {z : EuclideanPlane} (hz : z ∈ seg i) (hzD : z ∉ D) : seg i ⊆ Dᶜ := by
    intro w hw hwD
    have hconn : IsPreconnected (seg i) := by
      change IsPreconnected (f '' nextSegment T i.val)
      rw [hseg i]
      exact (isPathConnected_circleOpenArc _ _).isConnected.isPreconnected.image f hf.continuousOn
    have hcov : seg i ⊆ closure (Γ.drawing.U \ D) ∪ D := by
      rintro u ⟨v, _, rfl⟩
      by_cases h : f v ∈ D
      · exact Or.inr h
      · exact Or.inl (subset_closure ⟨hRU (hfr ▸ mem_range_self v), h⟩)
    obtain ⟨u, ⟨v, hv, rfl⟩, hu⟩ := (isPreconnected_closed_iff.mp hconn)
      (closure (Γ.drawing.U \ D)) D isClosed_closure hD.isCompact.isClosed hcov
      ⟨z, hz, (hcov hz).resolve_right hzD⟩ ⟨w, hw, hwD⟩
    exact nextSegment_subset_compl hv (closure_outside_cut Γ hD hnD hu)
  let ι := {i : T // seg i ⊆ Dᶜ}
  let x (i : ι) := f i.val.val
  let y (i : ι) := f (next i.val)
  let c (i : ι) := seg i.val ∪ {x i, y i}
  have hne (i : ι) : x i ≠ y i := hfi.ne (Ne.symm (hnext i.val).2)
  have hfeet (i : ι) : {x i, y i} ⊆ frontier D ∩ Γ.drawing.V := by
    rintro z (rfl | rfl)
    · exact i.val.property
    · exact (hnext i.val).1
  have hline (i : ι) : IsLineWithEnds (c i) (x i) (y i) := by
    change IsLineWithEnds (f '' nextSegment T i.val.val ∪ {x i, y i}) (x i) (y i)
    rw [hseg i.val]
    exact isLineWithEnds_image_circle_arc hf hfi (Ne.symm (hnext i.val).2)
  have hex (i : ι) : ∃ L A B, EarData D (c i) L A B (x i) (y i) :=
    exists_earData hD (hline i) (hne i)
      (frontier_eq_discBd_plane hD ▸ (hfeet i (mem_insert _ _)).1)
      (frontier_eq_discBd_plane hD ▸ (hfeet i (mem_insert_of_mem _ rfl)).1)
      (fun _ h => h.1.resolve_left (fun hz => i.property hz h.2))
  choose L A B hE using hex
  have hc (i : ι) : c i ⊆ discBd R :=
    union_subset (fun _ h => hfr ▸ image_subset_range _ _ h)
      (pair_subset (hfr ▸ mem_range_self _) (hfr ▸ mem_range_self _))
  let _ : Finite T := hTfin.to_subtype
  obtain ⟨I, _, F, hI, hnI, hRI, hIo, _⟩ := exists_normal_ear_expansion Γ hD hR ho hDo hRo hnD hnR
    (I := (univ : Set ι)) (L := L) (A := A) (B := B) (x := x) (y := y)
    (Set.toFinite _) (fun i _ => hE i) (by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro u ⟨hi, hni⟩ ⟨hj, hnj⟩
      obtain ⟨v, hv, rfl⟩ := hi.resolve_right hni
      obtain ⟨w, hw, he⟩ := hj.resolve_right hnj
      obtain rfl := hfi he
      have hu := exists_unique_nextSegment_of_mem_compl hTfin ⟨a₀, haT⟩ (nextSegment_subset_compl hv)
      exact hij (Subtype.ext (Subtype.ext (hu.unique ⟨i.val.property, hv⟩ ⟨j.val.property, hw⟩))))
    (fun i _ => hc i) (fun i _ => (hfeet i).trans inter_subset_right) (by
      intro z hz
      by_cases hzD : z ∈ D
      · exact Or.inl hzD
      obtain ⟨v, rfl⟩ := hfr.symm ▸ hz
      have hvT : v ∉ T := fun h => hzD (frontier_subset_iff_isClosed.mpr hD.isCompact.isClosed h.1)
      obtain ⟨i, ⟨hiT, hiv⟩, _⟩ := exists_unique_nextSegment_of_mem_compl hTfin ⟨a₀, haT⟩ hvT
      let j : ι := ⟨⟨i, hiT⟩, hout ⟨v, hiv, rfl⟩ hzD⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨j, mem_univ _, Or.inl ⟨v, hiv, rfl⟩⟩))
  exact ⟨ι, I, c, L, A, B, x, y, F, fun i _ => ⟨hc i, (hfeet i).trans inter_subset_right⟩,
    hI, hnI, hRI, hIo⟩

/-- If the cut lies inside the ring and there are two distinct drawn
contacts, the exterior arcs give a contained ear whenever the ring is
still missing. This includes cuts with vertex contacts and no ring edge. -/
theorem exists_contained_ear_of_circuit_contacts (Γ : GraphDrawing G EuclideanPlane)
    {D R : Set EuclideanPlane} (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hDR : D ⊆ R)
    {C : Graph V E} (hC : C ≤ G) (hbd : discBd R = graphDrawingSubgraphU Γ C)
    (hnD : IsNormal Γ D) (hmiss : ¬ discBd R ⊆ D)
    (hcontact : ∃ x y, x ≠ y ∧
      x ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V) ∧
      y ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V)) :
    ∃ (L A B c : Set EuclideanPlane) (x y : EuclideanPlane), EarData D c L A B x y ∧
      L ⊆ R ∧ c ⊆ discBd R ∧ {x, y} ⊆ Γ.drawing.V := by
  obtain ⟨_, I, c, L, A, B, x, y, F, hc, _, _, hcover, _⟩ := exists_ear_expansion_at_circuit Γ
    hD hR hR hDR Subset.rfl hnD (normal_of_circuit_boundary Γ hC hR hbd)
    (hbd.symm ▸ subgraphU_subset_U Γ hC) hcontact
  obtain ⟨p, hp, hpD⟩ := not_subset.mp hmiss
  obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp ((hcover (discBd_subset _ hp)).resolve_left hpD)
  have H := F.ear i hi
  refine ⟨L i, A i, B i, c i, x i, y i, H, subset_of_discBd_subset hR H.disc ?_, hc i hi⟩
  rw [H.bdL]
  exact union_subset (H.A_subset.trans ((discBd_subset _).trans hDR)) ((hc i hi).1.trans (discBd_subset _))

end Paper2.ExtKNTW18Nest
