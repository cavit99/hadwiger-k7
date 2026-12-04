module

public import Paper2.HighTangle.ReceiverCompassDrawing
public import Paper2.HighTangle.PlaneFaceCycles
public import Paper2.HighTangle.ReceiverPortCut
import Paper2.HighTangle.RimOrder
import GraphMinor.Surface.ChartCells
import GraphMinor.GM16.DiscPlaneCoordinates
import GraphMinor.GM16.TorsoEdgePiece

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- Use the original simple-graph vertex and edge labels for a subgraph. -/
def receiverLabelSubgraph (B : G.Subgraph) : Graph V (Sym2 V) :=
  ((Graph.ofSimpleGraph G).induce B.verts).restrict B.edgeSet

theorem receiverLabelSubgraph_le (B : G.Subgraph) : receiverLabelSubgraph B ≤ Graph.ofSimpleGraph G :=
  Graph.restrict_le.trans (Graph.induce_le (subset_univ _))

theorem receiverLabelSubgraph_edgeSet (B : G.Subgraph) : (receiverLabelSubgraph B).edgeSet = B.edgeSet := by
  apply GM16.edgeSet_induce_restrict_eq_of_ends_subset
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b => exact B.adj_sub (B.mem_edgeSet.1 he)
  · intro e he v hv
    obtain ⟨w, same, _⟩ := hv
    exact B.edge_vert (B.mem_edgeSet.1 (same ▸ he))

theorem receiverHostSubgraph_labelSubgraph (B : G.Subgraph) :
    receiverHostSubgraph (receiverLabelSubgraph_le B) = B := by
  refine Subgraph.ext rfl (funext₂ fun u v => propext ?_)
  exact (by
    rw [← Subgraph.mem_edgeSet, receiverHostSubgraph_edgeSet, receiverLabelSubgraph_edgeSet,
      Subgraph.mem_edgeSet])

private theorem hostSubgraph_mono {K L : Graph V (Sym2 V)} (h : K ≤ L)
    (host : L ≤ Graph.ofSimpleGraph G) :
    receiverHostSubgraph (h.trans host) ≤ receiverHostSubgraph host :=
  ⟨h.vertexSet_mono, fun _ _ e => h.isLink_mono e⟩

private theorem cycle_image_iff {H : SimpleGraph V} {R : Set V} (d : PlaneEmbedding H R)
    {a : V} (P : G.Walk a a) (hp : P.IsCycle) {z : ℂ} :
    z ∈ d.cycleImage P.support.dropLast ↔ ∃ u v, s(u, v) ∈ P.edges ∧ z ∈ d.line u v := by
  let l := P.support.dropLast
  have edges := cycle_edges_of_walk P hp
  change z ∈ ⋃ p ∈ l.zip (l.rotate 1), d.line p.1 p.2 ↔ _
  constructor
  · intro hz
    obtain ⟨⟨u, v⟩, hm, hl⟩ := mem_iUnion₂.1 hz
    exact ⟨u, v, edges ▸ List.mem_map.2 ⟨(u, v), hm, rfl⟩, hl⟩
  · rintro ⟨u, v, hm, hl⟩
    rw [← edges, List.mem_map] at hm
    obtain ⟨⟨x, y⟩, hm, he⟩ := hm
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_iUnion₂.2 ⟨(x, y), hm, hl⟩
    · exact mem_iUnion₂.2 ⟨(x, y), hm, d.line_comm y x ▸ hl⟩

private theorem cycle_image_of_labelled_walk {L : Graph V (Sym2 V)} (host : L ≤ Graph.ofSimpleGraph G)
    (Γ : GraphDrawing L ℂ) (d : PlaneEmbedding (receiverHostSubgraph host).spanningCoe L.vertexSet)
    (lines : ∀ u v, d.line u v = closure (graphDrawingEdgeSet Γ s(u, v)))
    {a : V} (P : G.Walk a a) (hp : P.IsCycle) (sub : receiverLabelSubgraph P.toSubgraph ≤ L) :
    d.cycleImage P.support.dropLast = graphDrawingSubgraphU Γ (receiverLabelSubgraph P.toSubgraph) := by
  have es : ∀ e : Sym2 V, e ∈ (receiverLabelSubgraph P.toSubgraph).edgeSet ↔ e ∈ P.edges := by
    intro e
    rw [receiverLabelSubgraph_edgeSet, P.mem_edges_toSubgraph]
  ext z
  rw [cycle_image_iff d P hp]
  constructor
  · rintro ⟨u, v, he, hz⟩
    exact Or.inr (mem_iUnion₂.2 ⟨s(u, v), (es _).2 he, lines u v ▸ hz⟩)
  · rintro (vertex | edge)
    · obtain ⟨v, hv, hz⟩ := mem_iUnion₂.1 vertex
      have hP : v ∈ P.support := P.mem_verts_toSubgraph.1 hv
      obtain ⟨e, he, incident⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).1 hP
      have hE := (es e).2 he
      obtain ⟨w, link⟩ : (receiverLabelSubgraph P.toSubgraph).Inc e v := by
        obtain ⟨x, y, link⟩ := (receiverLabelSubgraph P.toSubgraph).exists_isLink_of_mem_edgeSet hE
        have label : e = s(x, y) := ((sub.trans host).isLink_mono link).1
        rcases Sym2.mem_iff.1 (label ▸ incident) with rfl | rfl
        · exact ⟨y, link⟩
        · exact ⟨x, link.symm⟩
      have label : e = s(v, w) := ((sub.trans host).isLink_mono link).1
      refine ⟨v, w, label ▸ he, ?_⟩
      rw [lines, ← label]
      exact graphDrawingVertexSet_subset_closure_edge Γ (sub.isLink_mono link) hz
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 edge
      induction e using Sym2.inductionOn with
      | _ u v => exact ⟨u, v, (es _).1 he, (lines u v).symm ▸ hz⟩

/-- Give the receiver side of the drawn nest bounded plane coordinates.
The omitted disc is the actual remaining rural hole. The vertex and
subgraph registrations apply to the whole joint drawing. -/
theorem receiver_plane_coordinates_of_rural_band {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] (surface : IsClosedSurface S) (sphere : IsSphere S)
    {L : Graph V (Sym2 V)} (Γ : GraphDrawing L S) {B : Set S} (hole : IsClosedDisc B)
    (clear : Γ.drawing.U ⊆ (interior B)ᶜ) {p : ℕ} (D : Fin p → Set S)
    (C : Fin p → Graph V (Sym2 V)) (discs : ∀ i, IsClosedDisc (D i))
    (bounds : ∀ i, discBd (D i) = graphDrawingSubgraphU Γ (C i))
    (holes : ∀ i, B ⊆ interior (D i)) (nest : ∀ i j, i < j → D i ⊆ interior (D j)) :
    ∃ (γ : GraphDrawing L ℂ) (e : S → ℂ) (Δ : Fin p → Set ℂ),
      Continuous e ∧ InjOn e (interior B)ᶜ ∧
      (∀ i, IsClosedDisc (Δ i) ∧ frontier (Δ i) = graphDrawingSubgraphU γ (C i) ∧
        Δ i = e '' (interior (D i))ᶜ ∧ interior (Δ i) = e '' interior (interior (D i))ᶜ) ∧
      (∀ i j, i < j → Δ j ⊆ interior (Δ i)) ∧
      (∀ v : L.vertexSet, (γ.iso.vertexEquiv v).val = e (Γ.iso.vertexEquiv v).val) ∧
      ∀ R, graphDrawingSubgraphU γ R = e '' graphDrawingSubgraphU Γ R := by
  let A := (interior B)ᶜ
  let F (i : Fin p) := (interior (D i))ᶜ
  obtain ⟨hA, _⟩ := sphere_exterior_disc surface sphere hole
  obtain ⟨f, _, cont, inj, _, _, _⟩ := GM16.exists_plane_disc_coordinates hA
  let c := complexPlane.toHomeomorph.symm
  let e := c ∘ f
  have continuous : Continuous e := c.continuous.comp cont
  have injOn : InjOn e A := fun x hx y hy h => inj hx hy (c.injective h)
  obtain ⟨γ, _, _, loc, _, _, trace⟩ := GM09.GraphDrawing.transportOn Γ
    Γ.drawing.isClosed_U.isCompact continuous.continuousOn (injOn.mono clear)
  have sub (i : Fin p) : F i ⊆ A := compl_subset_compl.2 (interior_subset.trans (holes i))
  have outer (i : Fin p) := sphere_exterior_disc surface sphere (discs i)
  let Δ (i : Fin p) := e '' F i
  have shape (i : Fin p) : IsClosedDisc (Δ i) ∧ discBd (Δ i) = e '' discBd (F i) :=
    (outer i).1.image_injOn continuous.continuousOn (injOn.mono (sub i))
  have inter (i : Fin p) : interior (Δ i) = e '' interior (F i) := by
    have source : interior (F i) = F i \ discBd (F i) := by
      rw [← GM14.IsClosedDisc.frontier_eq_discBd surface (outer i).1, frontier,
        (outer i).1.isClosed.closure_eq, sdiff_sdiff_cancel_left interior_subset]
    rw [interior_eq_discInt_complex (shape i).1]
    change Δ i \ discBd (Δ i) = _
    rw [source, (shape i).2]
    exact (InjOn.image_sdiff_subset (injOn.mono (sub i)) (discBd_subset _)).symm
  refine ⟨γ, e, Δ, continuous, injOn, ?_, ?_, loc, trace⟩
  · intro i
    refine ⟨(shape i).1, ?_, rfl, inter i⟩
    rw [← Surface.subBd_eq_frontier, subBd_eq_discBd_complex (shape i).1, (shape i).2,
      (outer i).2, bounds i, trace]
  · intro i j hij
    rw [inter i]
    apply image_mono
    have comp : (D i)ᶜ ⊆ interior (F i) :=
      (discs i).isClosed.isOpen_compl.subset_interior_iff.2 (compl_subset_compl.2 interior_subset)
    exact (compl_subset_compl.2 (nest i j hij)).trans comp

/-- The actual drawing, rings and trimmed rails define a railed annulus
in the original host. Edges outside the drawn graph belong to the
exterior, and no edge of the drawn band is lost in the conversion. -/
theorem receiver_railed_annulus_of_plane_band {L T : Graph V (Sym2 V)} (Γ : GraphDrawing L ℂ)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (allV : L.vertexSet ∪ T.vertexSet = univ)
    (allE : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (odd : Odd p)
    (D : Fin p → Set ℂ) (discs : ∀ i, IsClosedDisc (D i))
    (nest : ∀ i j, i < j → D j ⊆ interior (D i))
    (base : Fin p → V) (ring : ∀ i, G.Walk (base i) (base i))
    (cycle : ∀ i, (ring i).IsCycle)
    (inL : ∀ i, receiverLabelSubgraph (ring i).toSubgraph ≤ L)
    (rim : ∀ i, frontier (D i) = graphDrawingSubgraphU Γ (receiverLabelSubgraph (ring i).toSubgraph))
    (start finish : Fin q → V) (rail : ∀ i, G.Walk (start i) (finish i))
    (path : ∀ i, (rail i).IsPath) (railL : ∀ i, receiverLabelSubgraph (rail i).toSubgraph ≤ L)
    (apart : Pairwise fun i j => Disjoint (rail i).toSubgraph.verts (rail j).toSubgraph.verts)
    (segments : ∀ i j, ∃ u v, ∃ P : G.Walk u v,
      P.IsPath ∧ P.toSubgraph = (ring i).toSubgraph ⊓ (rail j).toSubgraph)
    (railBand : ∀ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (rail i).toSubgraph) ⊆
      D ⟨0, by omega⟩ \ interior (D ⟨p - 1, by omega⟩))
    (restOutside : ∀ v : L.vertexSet, v.val ∈ T.vertexSet →
      (Γ.iso.vertexEquiv v).val ∉ D ⟨0, by omega⟩) :
    ∃ A : RailedAnnulus G p q,
      (∀ i, (A.ring i).toSubgraph = (ring i).toSubgraph) ∧
      (∀ i, (A.rail i).toSubgraph = (rail i).toSubgraph) ∧
      (∀ i, closedInner (A.drawing.cycleImage (A.ring i).support.dropLast) = D i ∧
        inner (A.drawing.cycleImage (A.ring i).support.dropLast) = interior (D i)) ∧
      (∀ v : A.compass.verts, ∃ hv : v.val ∈ L.vertexSet,
        A.drawing.pt v.val = (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val) ∧
      (∀ u v, A.compass.Adj u v → A.drawing.line u v = closure (graphDrawingEdgeSet Γ s(u, v))) ∧
      A.start = start ∧ A.finish = finish ∧
      (∀ i : Fin p, 0 < i.val → ∀ v : L.vertexSet,
        (Γ.iso.vertexEquiv v).val ∈ interior (D i) →
        v.val ∈ A.interiorPart.verts ∪
          {u ∈ A.compass.verts | A.drawing.pt u ∈ inner (A.drawing.cycleImage (A.ring i).support.dropLast)}) ∧
      (∀ i : Fin p, i.val < p - 1 → ∀ v ∈ A.interiorPart.verts ∪
          {u ∈ A.compass.verts | A.drawing.pt u ∈ inner (A.drawing.cycleImage (A.ring i).support.dropLast)},
        ∃ h : v ∈ L.vertexSet, (Γ.iso.vertexEquiv ⟨v, h⟩).val ∈ interior (D i)) ∧ receiverLabelSubgraph A.compass ≤ L := by
  let lo : Fin p := ⟨0, by omega⟩
  let hi : Fin p := ⟨p - 1, by omega⟩
  have lt : lo < hi := by change 0 < p - 1; omega
  obtain ⟨O, C, I, cL, oL, iL, coverV, coverE, shoreApart, contactO, contactI, _, _, exteriorBand,
    compassBand, innerBand, retain⟩ :=
    receiver_split_at_two_complex_rings Γ (inL lo) (inL hi) (discs lo) (discs hi) (nest lo hi lt)
      (rim lo) (rim hi)
  have circC (i : Fin p) : receiverLabelSubgraph (ring i).toSubgraph ≤ C := by
    apply retain _ (inL i)
    rw [← rim i]
    have clo : D i ⊆ D lo := (show lo ≤ i from Nat.zero_le _).lt_or_eq.elim
      (fun h => (nest lo i h).trans interior_subset) (fun h => h ▸ Subset.rfl)
    have chi : i ≤ hi := by have := i.isLt; change i.val ≤ p - 1; omega
    intro x hx
    refine ⟨clo ((discs i).isCompact.isClosed.frontier_subset hx), fun h => ?_⟩
    exact hx.2 (chi.lt_or_eq.elim (fun h' => nest i hi h' (interior_subset h)) (fun h' => h'.symm ▸ h))
  have railC (i : Fin q) := retain _ (railL i) (railBand i)
  let X := receiverHostSubgraph (cL.trans host)
  let Y := receiverHostSubgraph (oL.trans host) ⊔ receiverHostSubgraph rest
  let Z := receiverHostSubgraph (iL.trans host)
  have restC : Disjoint T.vertexSet C.vertexSet := disjoint_left.2 fun v ht hv =>
    restOutside ⟨v, cL.vertexSet_mono hv⟩ ht
      (compassBand (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv ⟨_, rfl⟩)).1
  have restI : Disjoint T.vertexSet I.vertexSet := disjoint_left.2 fun v ht hv =>
    restOutside ⟨v, iL.vertexSet_mono hv⟩ ht (interior_subset (nest lo hi lt
      (innerBand (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv ⟨_, rfl⟩))))
  have coversV : (Y ⊔ X ⊔ Z).verts = univ := by
    change (O.vertexSet ∪ T.vertexSet) ∪ C.vertexSet ∪ I.vertexSet = univ
    rw [show (O.vertexSet ∪ T.vertexSet) ∪ C.vertexSet ∪ I.vertexSet =
      (O.vertexSet ∪ C.vertexSet ∪ I.vertexSet) ∪ T.vertexSet by ac_rfl, coverV, allV]
  have coversE : (Y ⊔ X ⊔ Z).edgeSet = G.edgeSet := by
    simp only [Subgraph.edgeSet_sup, Y, X, Z, receiverHostSubgraph_edgeSet]
    rw [show (O.edgeSet ∪ T.edgeSet) ∪ C.edgeSet ∪ I.edgeSet =
      (O.edgeSet ∪ C.edgeSet ∪ I.edgeSet) ∪ T.edgeSet by ac_rfl, coverE, allE]
    rfl
  have covers : Y ⊔ X ⊔ Z = ⊤ := by
    refine Subgraph.ext coversV (funext₂ fun u v => propext ?_)
    rw [← Subgraph.mem_edgeSet, coversE, SimpleGraph.mem_edgeSet, Subgraph.top_adj]
  have borders : Y.verts ∩ X.verts = (ring lo).toSubgraph.verts := by
    change (O.vertexSet ∪ T.vertexSet) ∩ C.vertexSet = _
    rw [union_inter_distrib_right, contactO, restC.inter_eq, union_empty]
    rfl
  have rings : ∀ i, (ring i).toSubgraph ≤ X := by
    intro i
    have h := hostSubgraph_mono (circC i) (cL.trans host)
    rwa [receiverHostSubgraph_labelSubgraph] at h
  have rails : ∀ i, (rail i).toSubgraph ≤ X := by
    intro i
    have h := hostSubgraph_mono (railC i) (cL.trans host)
    rwa [receiverHostSubgraph_labelSubgraph] at h
  obtain ⟨γ, _, _, _, loc, _, edge, trace⟩ := GM09.GraphDrawing.ofSubgraph Γ cL
  obtain ⟨d, whole, points, lines⟩ := receiver_plane_embedding_on_host_labels (cL.trans host) γ
  have rimImage (i : Fin p) : d.cycleImage (ring i).support.dropLast = frontier (D i) :=
    (cycle_image_of_labelled_walk (cL.trans host) γ d lines (ring i) (cycle i) (circC i)).trans
      ((trace _ (circC i)).trans (rim i).symm)
  have domain (i : Fin p) : closedInner (d.cycleImage (ring i).support.dropLast) = D i ∧
      inner (d.cycleImage (ring i).support.dropLast) = interior (D i) := by
    have eq : discBd (D i) = d.cycleImage (ring i).support.dropLast :=
      (subBd_eq_discBd_complex (discs i)).symm.trans ((Surface.subBd_eq_frontier _).trans (rimImage i).symm)
    let F := d.cycleImage (ring i).support.dropLast
    change discBd (D i) = F at eq
    have arc : IsOArc F := eq ▸ (discs i).isOArc_discBd
    have closed := eq_closedInner_of_discBd arc (discs i) eq
    refine ⟨closed.symm, ?_⟩
    rw [interior_eq_discInt_complex (discs i)]
    change Surface.inner F = D i \ discBd (D i)
    rw [eq, closed]
    exact Set.ext fun z => ⟨fun h => ⟨Or.inl h, (isJordanParts arc.some).inner_subset_compl h⟩,
      fun h => h.1.resolve_right h.2⟩
  have ringsApart : Pairwise fun i j => Disjoint (ring i).toSubgraph.verts (ring j).toSubgraph.verts := by
    suffices hs : ∀ i j, i < j → Disjoint (ring i).toSubgraph.verts (ring j).toSubgraph.verts by
      intro i j ne
      exact (lt_or_gt_of_ne ne).elim (hs i j) (fun h => (hs j i h).symm)
    intro i j hij
    refine disjoint_left.2 fun v ha hb => ?_
    let z := (Γ.iso.vertexEquiv ⟨v, (inL i).vertexSet_mono ha⟩).val
    have ha' : z ∈ frontier (D i) := rim i ▸ graphDrawingVertexSet_subset_subgraphU_of_mem Γ ha ⟨_, rfl⟩
    have hb' : z ∈ frontier (D j) := rim j ▸ graphDrawingVertexSet_subset_subgraphU_of_mem Γ hb ⟨_, rfl⟩
    exact ha'.2 (nest i j hij ((discs j).isCompact.isClosed.frontier_subset hb'))
  let A : RailedAnnulus G p q :=
    { rings_ge := hp, rails_ge := hq, rings_odd := odd
      compass := X, exterior := Y, interiorPart := Z, covers := covers
      shores_disjoint := disjoint_union_left.2 ⟨shoreApart, restI⟩
      drawing := d, base := base, ring := ring, ring_cycle := cycle, ring_embedded := rings
      ring_disjoint := ringsApart
      nested := fun i j h => (domain j).1.symm ▸ (domain i).2.symm ▸ nest i j h
      within := by
        change d.U ⊆ closedInner (d.cycleImage (ring lo).support.dropLast) \
          Surface.inner (d.cycleImage (ring hi).support.dropLast)
        rw [(domain lo).1, (domain hi).2, whole, trace C le_rfl]
        exact compassBand
      exterior_contact := borders, interior_contact := contactI
      start := start, finish := finish, rail := rail, rail_path := path, rail_embedded := rails
      rail_disjoint := apart, segment := segments }
  refine ⟨A, fun _ => rfl, fun _ => rfl, domain, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact fun v => ⟨cL.vertexSet_mono v.2, (points v).trans (loc v)⟩
  · intro u v h
    exact (lines u v).trans (congrArg closure (edge _ (show C.IsLink s(u,v) u v from h).edge_mem))

  · intro i hi₀ v inside
    have outside : v.val ∉ O.vertexSet := by
      intro hv
      have onO : (Γ.iso.vertexEquiv v).val ∈ graphDrawingSubgraphU Γ O :=
        graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv ⟨v.2, rfl⟩
      exact exteriorBand onO (nest lo i hi₀ (interior_subset inside))
    rcases (show v.val ∈ O.vertexSet ∪ C.vertexSet ∪ I.vertexSet from coverV.symm ▸ v.2) with h | h
    · have hc := h.resolve_left outside
      exact Or.inr ⟨hc, (domain i).2.symm ▸ ((points ⟨v.val, hc⟩).trans (loc ⟨v.val, hc⟩)).symm ▸ inside⟩
    · exact Or.inl h

  · intro i hi' v hv
    rcases hv with h | ⟨hc, hin⟩
    · let hL := iL.vertexSet_mono h
      have onI : (Γ.iso.vertexEquiv ⟨v, hL⟩).val ∈ graphDrawingSubgraphU Γ I :=
        graphDrawingVertexSet_subset_subgraphU_of_mem Γ h ⟨hL, rfl⟩
      exact ⟨hL, nest i hi hi' (innerBand onI)⟩
    · let hL := cL.vertexSet_mono hc
      have eq := (points ⟨v, hc⟩).trans (loc ⟨v, hc⟩)
      exact ⟨hL, eq ▸ ((domain i).2 ▸ hin)⟩

  · apply (Compatible.of_le_le (receiverLabelSubgraph_le A.compass) host).le_iff.2
    refine ⟨cL.vertexSet_mono, ?_⟩
    rw [receiverLabelSubgraph_edgeSet]
    change (receiverHostSubgraph (cL.trans host)).edgeSet ⊆ L.edgeSet
    rw [receiverHostSubgraph_edgeSet]
    exact cL.edgeSet_mono

/-- The literal cycles and rails obtained on the glued surface give
the partially plane host graph required by linkage combing. -/
theorem receiver_railed_annulus_of_surface_band {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] (surface : IsClosedSurface S) (sphere : IsSphere S)
    {L T : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (allV : L.vertexSet ∪ T.vertexSet = univ)
    (allE : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    {B : Set S} (hole : IsClosedDisc B) (clear : Γ.drawing.U ⊆ (interior B)ᶜ)
    (shared : ∀ v : L.vertexSet, v.val ∈ T.vertexSet → (Γ.iso.vertexEquiv v).val ∈ B)
    {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (odd : Odd p)
    (D : Fin p → Set S) (discs : ∀ i, IsClosedDisc (D i))
    (holes : ∀ i, B ⊆ interior (D i)) (nest : ∀ i j, i < j → D i ⊆ interior (D j))
    (base : Fin p → V) (ring : ∀ i, G.Walk (base i) (base i))
    (cycle : ∀ i, (ring i).IsCycle)
    (inL : ∀ i, receiverLabelSubgraph (ring i).toSubgraph ≤ L)
    (rim : ∀ i, discBd (D i) = graphDrawingSubgraphU Γ (receiverLabelSubgraph (ring i).toSubgraph))
    (start finish : Fin q → V) (rail : ∀ i, G.Walk (start i) (finish i))
    (path : ∀ i, (rail i).IsPath) (railL : ∀ i, receiverLabelSubgraph (rail i).toSubgraph ≤ L)
    (apart : Pairwise fun i j => Disjoint (rail i).toSubgraph.verts (rail j).toSubgraph.verts)
    (segments : ∀ i j, ∃ u v, ∃ P : G.Walk u v,
      P.IsPath ∧ P.toSubgraph = (ring i).toSubgraph ⊓ (rail j).toSubgraph)
    (railBand : ∀ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (rail i).toSubgraph) ⊆
      (interior (D ⟨0, by omega⟩))ᶜ \ interior (interior (D ⟨p - 1, by omega⟩))ᶜ) :
    ∃ (A : RailedAnnulus G p q) (e : S → ℂ),
      (∀ i, (A.ring i).toSubgraph = (ring i).toSubgraph) ∧
      (∀ i, (A.rail i).toSubgraph = (rail i).toSubgraph) ∧
      (∀ i, closedInner (A.drawing.cycleImage (A.ring i).support.dropLast) = e '' (interior (D i))ᶜ ∧
        inner (A.drawing.cycleImage (A.ring i).support.dropLast) = e '' interior (interior (D i))ᶜ) ∧
      (∀ v : A.compass.verts, ∃ hv : v.val ∈ L.vertexSet,
        A.drawing.pt v.val = e (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val) ∧
      A.start = start ∧ A.finish = finish ∧ InjOn e (interior B)ᶜ ∧
      (∀ i : Fin p, 0 < i.val → ∀ v : L.vertexSet,
        (Γ.iso.vertexEquiv v).val ∈ interior (interior (D i))ᶜ →
        v.val ∈ A.interiorPart.verts ∪
          {u ∈ A.compass.verts | A.drawing.pt u ∈ inner (A.drawing.cycleImage (A.ring i).support.dropLast)}) ∧
      (∀ i : Fin p, i.val < p - 1 → ∀ v ∈ A.interiorPart.verts ∪
          {u ∈ A.compass.verts | A.drawing.pt u ∈ inner (A.drawing.cycleImage (A.ring i).support.dropLast)},
        ∃ h : v ∈ L.vertexSet, (Γ.iso.vertexEquiv ⟨v, h⟩).val ∈ interior (interior (D i))ᶜ) ∧ receiverLabelSubgraph A.compass ≤ L := by
  obtain ⟨γ, e, Δ, _, inj, shape, nested, pos, trace⟩ := receiver_plane_coordinates_of_rural_band
    surface sphere Γ hole clear D (fun i => receiverLabelSubgraph (ring i).toSubgraph) discs rim holes nest
  let lo : Fin p := ⟨0, by omega⟩
  let hi : Fin p := ⟨p - 1, by omega⟩
  have chartDomain (i : Fin p) : (interior (D i))ᶜ ⊆ (interior B)ᶜ :=
    compl_subset_compl.2 (interior_subset.trans (holes i))
  have newBand (i : Fin q) : graphDrawingSubgraphU γ (receiverLabelSubgraph (rail i).toSubgraph) ⊆
      Δ lo \ interior (Δ hi) := by
    rw [trace, (shape lo).2.2.1, (shape hi).2.2.2]
    rintro _ ⟨x, hx, rfl⟩
    have h := railBand i hx
    refine ⟨mem_image_of_mem e h.1, ?_⟩
    rintro ⟨y, hy, eq⟩
    exact h.2 (inj (chartDomain hi (interior_subset hy)) (chartDomain lo h.1) eq ▸ hy)
  have restOutside (v : L.vertexSet) (hv : v.val ∈ T.vertexSet) :
      (γ.iso.vertexEquiv v).val ∉ Δ lo := by
    rw [pos, (shape lo).2.2.1]
    rintro ⟨x, hx, eq⟩
    have hv' := clear (Γ.drawing.V_subset_U (Γ.iso.vertexEquiv v).property)
    exact hx (inj (chartDomain lo hx) hv' eq ▸ holes lo (shared v hv))
  obtain ⟨A, rings, rails, domains, atPoint, _, startEq, finishEq, side, sound, compassLe⟩ := receiver_railed_annulus_of_plane_band γ host rest allV allE
    hp hq odd Δ (fun i => (shape i).1) nested base ring cycle inL (fun i => (shape i).2.1)
    start finish rail path railL apart segments newBand restOutside
  refine ⟨A, e, rings, rails, fun i => ⟨(domains i).1.trans (shape i).2.2.1,
    (domains i).2.trans (shape i).2.2.2⟩, ?_, startEq, finishEq, inj, ?_, ?_, compassLe⟩
  · intro v
    obtain ⟨hv, eq⟩ := atPoint v
    exact ⟨hv, eq.trans (pos ⟨v.val, hv⟩)⟩
  · intro i hi v location
    apply side i hi v
    rw [pos, (shape i).2.2.2]
    exact mem_image_of_mem e location

  · intro i hi v hv
    obtain ⟨hL, location⟩ := sound i hi v hv
    rw [pos, (shape i).2.2.2] at location
    obtain ⟨s, hs, eq⟩ := location
    have sChart := chartDomain i (interior_subset hs)
    have vChart := clear (Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hL⟩).property)
    exact ⟨hL, inj sChart vChart eq ▸ hs⟩

/-- In the drawn compass, membership of a ring is exactly membership
of its Jordan curve at a vertex's registered point. -/
theorem RailedAnnulus.vertex_on_ring_iff {p q : ℕ} (A : RailedAnnulus G p q)
    (i : Fin p) {v : V} (hv : v ∈ A.compass.verts) :
    A.drawing.pt v ∈ A.drawing.cycleImage (A.ring i).support.dropLast ↔
      v ∈ (A.ring i).toSubgraph.verts := by
  rw [cycle_image_iff A.drawing _ (A.ring_cycle i)]
  constructor
  · rintro ⟨u, w, e, h⟩
    have adj := Walk.adj_toSubgraph_iff_mem_edges.2 e
    have comp := (A.ring_embedded i).2 adj
    rcases A.drawing.avoid u (A.compass.edge_vert comp) w (A.compass.edge_vert comp.symm) comp v hv h with rfl | rfl
    · exact (A.ring i).toSubgraph.edge_vert adj
    · exact (A.ring i).toSubgraph.edge_vert adj.symm
  · intro hm
    have hs := (A.ring i).mem_verts_toSubgraph.1 hm
    obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (A.ring_cycle i).not_nil).1 hs
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    have adj := (A.ring_embedded i).2 (Walk.adj_toSubgraph_iff_mem_edges.2 he)
    exact ⟨v, w, he, (A.drawing.isLine v hv w (A.compass.edge_vert adj.symm) adj).left_mem⟩

/-- The central cut of a combed host is an actual graph partition at the
inward rail feet. The two end conditions register the trimmed rails on
the outer and inner rings of the compass. -/
theorem RailedAnnulus.cut_combed_middle_ring [Finite V] {p q : ℕ} (A : RailedAnnulus G p q) (hp : 5 ≤ p)
    {B : G.Subgraph} (combed : A.image B ∩ A.middleFive hp ⊆ ⋃ j, A.image (A.rail j).toSubgraph)
    (startRim : ∀ j, A.start j ∈ (A.ring ⟨0, by omega⟩).toSubgraph.verts)
    (finishRim : ∀ j, A.finish j ∈ (A.ring ⟨p - 1, by omega⟩).toSubgraph.verts) :
    let i : Fin p := ⟨p / 2, by omega⟩
    let F := A.drawing.cycleImage (A.ring i).support.dropLast
    let I := A.interiorPart.verts ∪ {v ∈ A.compass.verts | A.drawing.pt v ∈ Surface.inner F}
    let ports := {v | v ∉ I ∧ ∃ w ∈ I, B.Adj v w}
    ∃ out part : G.Subgraph, out ⊔ part = B ∧ Disjoint out.edgeSet part.edgeSet ∧
      out.verts = B.verts \ I ∧ part.verts = (B.verts ∩ I) ∪ ports ∧
      out.verts ∩ part.verts = ports ∧ ports ⊆ (A.ring i).toSubgraph.verts ∧ ports.ncard ≤ q ∧
      ∃ rail : ports ↪ Fin q, ∀ x : ports,
        ∃ y ∈ I \ (A.ring i).toSubgraph.verts, (A.rail (rail x)).toSubgraph.Adj x.val y ∧
          ∀ z, part.Adj x.val z ↔ z = y := by
  intro i F I ports
  let first : Fin p := ⟨0, by omega⟩
  let last : Fin p := ⟨p - 1, by omega⟩
  let upper : Fin p := ⟨p / 2 - 2, by omega⟩
  let lower : Fin p := ⟨p / 2 + 2, by omega⟩
  let curve (j : Fin p) := A.drawing.cycleImage (A.ring j).support.dropLast
  have arc (j : Fin p) : IsOArc (curve j) := by
    have hc := cycle_list_of_walk (A.ring j) (A.ring_cycle j)
    have simple : IsCycleList A.compass.spanningCoe (A.ring j).support.dropLast := by
      refine ⟨hc.1, hc.2.1, ?_⟩
      intro ⟨u, v⟩ h
      exact (A.ring_embedded j).2 (Walk.adj_toSubgraph_iff_mem_edges.2
        (cycle_edges_of_walk (A.ring j) (A.ring_cycle j) ▸ List.mem_map.2 ⟨(u, v), h, rfl⟩))
    exact A.drawing.isOArc_cycleImage simple (fun x hx => (A.ring_embedded j).1
      ((A.ring j).mem_verts_toSubgraph.2 (List.mem_of_mem_dropLast hx)))
  let Jordan (j : Fin p) := isJordanParts (arc j).some
  have closed (j : Fin p) := (isClosedDisc_closedInner (arc j)).1.isCompact.isClosed
  have frontierEq : frontier (closedInner F) = F := by
    rw [← Surface.subBd_eq_frontier, subBd_eq_discBd_complex (isClosedDisc_closedInner (arc i)).1]
    exact (isClosedDisc_closedInner (arc i)).2
  have rimCmp {j : Fin p} {v : V} (hv : v ∈ (A.ring j).toSubgraph.verts) : v ∈ A.compass.verts :=
    (A.ring_embedded j).1 hv
  have rimPt {j : Fin p} {v : V} (hv : v ∈ (A.ring j).toSubgraph.verts) : A.drawing.pt v ∈ curve j :=
    (A.vertex_on_ring_iff j (rimCmp hv)).2 hv
  have insideCmp {v : V} (hv : v ∈ A.compass.verts) : v ∈ I ↔ A.drawing.pt v ∈ Surface.inner F := by
    refine ⟨?_, fun h => Or.inr ⟨hv, h⟩⟩
    rintro (h | h)
    · have ring : v ∈ (A.ring last).toSubgraph.verts := A.interior_contact ▸ ⟨h, hv⟩
      exact A.nested i last (by change p / 2 < p - 1; omega) (Or.inr (rimPt ring))
    · exact h.2
  have outsideFirst {v : V} (hv : v ∈ (A.ring first).toSubgraph.verts) : v ∉ I := by
    intro h
    exact (Jordan first).inner_subset_compl (A.nested first i (by change 0 < p / 2; omega)
      (Or.inl ((insideCmp (rimCmp hv)).1 h))) (rimPt hv)
  have strict : Disjoint I (A.ring i).toSubgraph.verts := disjoint_left.2 fun _ hin hr =>
    (Jordan i).inner_subset_compl ((insideCmp (rimCmp hr)).1 hin) (rimPt hr)
  have side {u v : V} (e : A.compass.Adj u v)
      (hu : u ∉ (A.ring i).toSubgraph.verts) (hv : v ∉ (A.ring i).toSubgraph.verts) :
      u ∈ I ↔ v ∈ I := by
    have uc := A.compass.edge_vert e
    have vc := A.compass.edge_vert e.symm
    have line := A.drawing.isLine u uc v vc e
    have avoid : Disjoint (A.drawing.line u v) F := by
      refine disjoint_left.2 fun z hz hr => ?_
      obtain ⟨x, y, he, hxy⟩ := (cycle_image_iff A.drawing _ (A.ring_cycle i)).1 hr
      have adj := Walk.adj_toSubgraph_iff_mem_edges.2 he
      have cmp := (A.ring_embedded i).2 adj
      have ne : s(u, v) ≠ s(x, y) := by
        rintro eq
        rcases Sym2.eq_iff.1 eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu ((A.ring i).toSubgraph.edge_vert adj)
        · exact hu ((A.ring i).toSubgraph.edge_vert adj.symm)
      obtain ⟨w, ⟨ends, onRim⟩, _⟩ := A.drawing.inter u uc v vc x (A.compass.edge_vert cmp)
        y (A.compass.edge_vert cmp.symm) e cmp ne ⟨hz, hxy⟩
      have hrim : w ∈ (A.ring i).toSubgraph.verts := onRim.elim
        (fun eq => eq.symm ▸ (A.ring i).toSubgraph.edge_vert adj)
        (fun eq => eq.symm ▸ (A.ring i).toSubgraph.edge_vert adj.symm)
      exact ends.elim (fun eq => hu (eq ▸ hrim)) (fun eq => hv (eq ▸ hrim))
    rw [insideCmp uc, insideCmp vc]
    rcases GM14.subset_or_disjoint_of_frontier (closed i) line.isPreconnected_self (frontierEq.symm ▸ avoid) with h | h
    · have inside {w : V} (wC : w ∈ A.compass.verts) (wrim : w ∉ (A.ring i).toSubgraph.verts)
          (wl : A.drawing.pt w ∈ A.drawing.line u v) : A.drawing.pt w ∈ Surface.inner F :=
        (h wl).resolve_right fun e => wrim ((A.vertex_on_ring_iff i wC).1 e)
      exact iff_of_true (inside uc hu line.left_mem) (inside vc hv line.right_mem)
    · exact iff_of_false (fun h' => disjoint_left.1 h line.left_mem (Or.inl h'))
        (fun h' => disjoint_left.1 h line.right_mem (Or.inl h'))
  have exteriorOutside {v : V} (hv : v ∈ A.exterior.verts) : v ∉ I := by
    rintro (hi | ⟨hc, h⟩)
    · exact disjoint_left.1 A.shores_disjoint hv hi
    · exact outsideFirst (A.exterior_contact ▸ ⟨hv, hc⟩) (Or.inr ⟨hc, h⟩)
  apply A.cut_at_inward_ports hp i I combed
  · intro j
    exact fun h => h.elim (outsideFirst (startRim j)) (fun h =>
      disjoint_left.1 (A.ring_disjoint (show first ≠ i from by
        intro he
        have eq := congrArg Fin.val he
        change 0 = p / 2 at eq
        omega))
        (startRim j) h)
  · intro j
    have hr := finishRim j
    have hI : A.finish j ∈ I := (insideCmp (rimCmp hr)).2
      (A.nested i last (by change p / 2 < p - 1; omega) (Or.inr (rimPt hr)))
    exact ⟨hI, fun h => disjoint_left.1 strict hI h⟩
  · exact fun j _ _ e => side ((A.rail_embedded j).2 e)
  · exact strict
  · intro u v e hu hv
    have top : (⊤ : G.Subgraph).Adj u v := Subgraph.top_adj.2 (B.adj_sub e)
    rw [← A.covers, Subgraph.sup_adj, Subgraph.sup_adj] at top
    rcases top with (h | h) | h
    · exact (exteriorOutside (A.exterior.edge_vert h.symm) hv).elim
    · have hr : u ∈ (A.ring i).toSubgraph.verts := by
        by_contra hr
        exact hu ((side h hr (fun e => disjoint_left.1 strict hv e)).2 hv)
      let O := Surface.inner (curve upper) \ closedInner (curve lower)
      have ho : IsOpen O := (Jordan upper).isOpen_inner.sdiff (closed lower)
      have uO : A.drawing.pt u ∈ O := ⟨A.nested upper i (by change p / 2 - 2 < p / 2; omega)
        (Or.inr (rimPt hr)), fun h => (Jordan i).inner_subset_compl
          (A.nested i lower (by change p / 2 < p / 2 + 2; omega) h) (rimPt hr)⟩
      have inBelt : O ⊆ A.middleFive hp := fun _ hz => ⟨Or.inl hz.1, fun h => hz.2 (Or.inl h)⟩
      have line := A.drawing.isLine u (A.compass.edge_vert h) v (A.compass.edge_vert h.symm) h
      obtain ⟨z, hzO, hz⟩ := (mem_closure_iff_nhds.1 (line.subset_closure_diff line.left_mem)) O (ho.mem_nhds uO)
      exact ⟨hr, h, z, hz, inBelt hzO⟩
    · exact (hu (Or.inl (A.interiorPart.edge_vert h))).elim

end Paper2.HighTangle
