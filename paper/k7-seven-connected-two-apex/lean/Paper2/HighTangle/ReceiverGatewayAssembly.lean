module

public import Paper2.HighTangle.ReceiverBandRails
public import Paper2.HighTangle.ReceiverRailFeet
public import Paper2.HighTangle.ReceiverPortSubsequence
public import Paper2.HighTangle.ReceiverPortOrder
public import Paper2.HighTangle.ReceiverReconstructedNest
import Paper2.HighTangle.AnnulusTail
import GraphMinor.GM09.Section3a

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.GM09.PlanarNests GraphMinor.Surface

variable {V S : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}

/-- The original inward rails and their registration at the cutting ring.
The prototype rail of the compass is contained in its corresponding
rerouted walk, which already reaches the protected receiver disc. -/
structure ReceiverAnnulusAccess {L : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    {p q : ℕ} (A : RailedAnnulus G p q) (guard : Set S) where
  disc : Set S
  closedDisc : IsClosedDisc disc
  guardInside : guard ⊆ interior disc
  compassLe : receiverLabelSubgraph A.compass ≤ L
  centreLe : receiverLabelSubgraph
    (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph ≤ L
  centreTrace : frontier disc = graphDrawingSubgraphU Γ
    (receiverLabelSubgraph (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph)
  inside : ∀ v : L.vertexSet, (Γ.iso.vertexEquiv v).val ∈ interior disc →
    v.val ∈ A.interiorPart.verts ∪ {u ∈ A.compass.verts |
      A.drawing.pt u ∈ inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)}
  sideSound : ∀ v ∈ A.interiorPart.verts ∪ {u ∈ A.compass.verts |
      A.drawing.pt u ∈ inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)},
    ∃ h : v ∈ L.vertexSet, (Γ.iso.vertexEquiv ⟨v, h⟩).val ∈ interior disc
  compassInside : ∀ v : L.vertexSet, v.val ∈ A.compass.verts →
    ((Γ.iso.vertexEquiv v).val ∈ interior disc ↔ A.drawing.pt v.val ∈ inner
      (A.drawing.cycleImage (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast))
  anchor : Fin q ↪ L.vertexSet
  anchorPoint : ∀ i, (Γ.iso.vertexEquiv (anchor i)).val ∈ guard
  endLabel : Fin q → V
  raw : ∀ i, G.Walk (anchor i).val (endLabel i)
  rawLe : ∀ i, receiverLabelSubgraph (raw i).toSubgraph ≤ L
  rawApart : Pairwise fun i j => Disjoint (raw i).toSubgraph.verts (raw j).toSubgraph.verts
  railSub : ∀ i, (A.rail i).toSubgraph ≤ (raw i).toSubgraph
  tail : ∀ i (x y : L.vertexSet), x.val ∈ (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph.verts →
    (Γ.iso.vertexEquiv y).val ∈ interior disc → (A.rail i).toSubgraph.Adj x.val y.val →
    ∃ P : G.Walk (anchor i).val x.val, P.IsPath ∧ P.toSubgraph ≤ (raw i).toSubgraph ∧
      receiverLabelSubgraph P.toSubgraph ≤ L ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph P.toSubgraph) ⊆ disc ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph P.toSubgraph) ∩ frontier disc =
        {(Γ.iso.vertexEquiv x).val}

theorem receiver_drawn_walk_vertices (F : SurfaceGraphDrawing S G)
    {a b : V} (W : G.Walk a b) :
    (GM11.walkDrawing F.drawing (F.walk W)).V = F.vertexPoint '' walkVertices W := by
  rw [GM11.walkDrawing_V, F.walk_support]
  ext x
  exact List.mem_map

theorem receiver_drawn_walk_edges (F : SurfaceGraphDrawing S G)
    {a b : V} (W : G.Walk a b) :
    (GM11.walkDrawing F.drawing (F.walk W)).E = F.edgePoint '' {e | e ∈ W.edges} := by
  rw [GM11.walkDrawing_E, F.walk_edges]
  ext x
  exact List.mem_map

/-- Inclusion of walks drawn in one labelled surface drawing preserves their
actual subgraphs. -/
theorem receiver_drawn_walk_subgraph (F : SurfaceGraphDrawing S G)
    {a b c d : V} (P : G.Walk a b) (Q : G.Walk c d)
    (h : (GM11.walkDrawing F.drawing (F.walk P)).IsSubdrawing
      (GM11.walkDrawing F.drawing (F.walk Q))) :
    P.toSubgraph ≤ Q.toSubgraph := by
  constructor
  · intro v hv
    have loc := h.1 ((receiver_drawn_walk_vertices F P).symm ▸
      mem_image_of_mem F.vertexPoint (P.mem_verts_toSubgraph.1 hv))
    obtain ⟨w, hw, e⟩ := receiver_drawn_walk_vertices F Q ▸ loc
    exact Q.mem_verts_toSubgraph.2 (F.vertexPoint_injective e ▸ hw)
  · intro u v edge
    have he := Walk.adj_toSubgraph_iff_mem_edges.1 edge
    have loc := h.2 ((receiver_drawn_walk_edges F P).symm ▸ mem_image_of_mem F.edgePoint he)
    obtain ⟨e, he', eq⟩ := receiver_drawn_walk_edges F Q ▸ loc
    exact Walk.adj_toSubgraph_iff_mem_edges.2
      (F.edgePoint_injOn (Q.edges_subset_edgeSet he') (P.edges_subset_edgeSet he) eq ▸ he')

omit [T2Space S] in
/-- Every active port of the actual combed cut has a distinct inward
walk on its original rerouted rail. It leaves the exterior witness at
once and reaches the prescribed planted guard. -/
theorem ReceiverAnnulusAccess.port_tails {L : Graph V (Sym2 V)} {Γ : GraphDrawing L S}
    {p q : ℕ} {A : RailedAnnulus G p q} {guard : Set S} (access : ReceiverAnnulusAccess Γ A guard)
    {ports exterior : Set V} (rail : ports ↪ Fin q)
    (onRim : ports ⊆ (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph.verts)
    (off : Disjoint exterior (A.interiorPart.verts ∪ {u ∈ A.compass.verts |
      A.drawing.pt u ∈ inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)}))
    (inward : ∀ x : ports, ∃ y ∈ A.interiorPart.verts ∪ {u ∈ A.compass.verts |
      A.drawing.pt u ∈ inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)},
      (A.rail (rail x)).toSubgraph.Adj x.val y) :
    ∃ P : ∀ x : ports, G.Walk x.val (access.anchor (rail x)).val,
      (∀ x, (P x).IsPath ∧ receiverLabelSubgraph (P x).toSubgraph ≤ L ∧
        graphDrawingSubgraphU Γ (receiverLabelSubgraph (P x).toSubgraph) ⊆ access.disc ∧
        graphDrawingSubgraphU Γ (receiverLabelSubgraph (P x).toSubgraph) ∩ frontier access.disc =
          {(Γ.iso.vertexEquiv ⟨x.val, access.centreLe.vertexSet_mono (onRim x.2)⟩).val} ∧
        walkVertices (P x) ∩ exterior ⊆ {x.val}) ∧
      Pairwise fun x y => Disjoint (walkVertices (P x)) (walkVertices (P y)) := by
  classical
  let atPort (x : ports) : L.vertexSet := ⟨x.val, access.centreLe.vertexSet_mono (onRim x.2)⟩
  have approach (x : ports) : ∃ Q : G.Walk (access.anchor (rail x)).val x.val,
      Q.IsPath ∧ Q.toSubgraph ≤ (access.raw (rail x)).toSubgraph ∧
      receiverLabelSubgraph Q.toSubgraph ≤ L ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph Q.toSubgraph) ⊆ access.disc ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph Q.toSubgraph) ∩ frontier access.disc =
        {(Γ.iso.vertexEquiv (atPort x)).val} := by
    obtain ⟨y, hy, e⟩ := inward x
    obtain ⟨hyL, point⟩ := access.sideSound y hy
    exact access.tail (rail x) (atPort x) ⟨y, hyL⟩ (onRim x.2) point e
  choose Q isPath raw below trace meeting using approach
  let P (x : ports) := (Q x).reverse
  refine ⟨P, ?_, ?_⟩
  · intro x
    have graphEq : (P x).toSubgraph = (Q x).toSubgraph := Walk.toSubgraph_reverse _
    refine ⟨(isPath x).reverse, graphEq.symm ▸ below x, graphEq.symm ▸ trace x, graphEq.symm ▸ meeting x, ?_⟩
    rintro v ⟨hv, he⟩
    have hvQ : v ∈ (Q x).toSubgraph.verts := graphEq ▸ (P x).mem_verts_toSubgraph.2 hv
    let vL : L.vertexSet := ⟨v, (below x).vertexSet_mono hvQ⟩
    have located : (Γ.iso.vertexEquiv vL).val ∈ graphDrawingSubgraphU Γ (receiverLabelSubgraph (Q x).toSubgraph) :=
      graphDrawingVertexSet_subset_subgraphU_of_mem Γ hvQ ⟨vL.2, rfl⟩
    have notStrict : (Γ.iso.vertexEquiv vL).val ∉ interior access.disc :=
      fun h => disjoint_left.1 off he (access.inside vL h)
    have onFront : (Γ.iso.vertexEquiv vL).val ∈ frontier access.disc :=
      ⟨subset_closure (trace x located), notStrict⟩
    have both : (Γ.iso.vertexEquiv vL).val ∈
        graphDrawingSubgraphU Γ (receiverLabelSubgraph (Q x).toSubgraph) ∩ frontier access.disc :=
      ⟨located, onFront⟩
    have samePoint : (Γ.iso.vertexEquiv vL).val = (Γ.iso.vertexEquiv (atPort x)).val :=
      mem_singleton_iff.1 (meeting x ▸ both)
    exact mem_singleton_iff.2 (congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext samePoint)))
  · intro x y ne
    apply (access.rawApart (rail.injective.ne ne)).mono
    · simpa only [P, walkVertices, Walk.support_reverse, List.mem_reverse, Walk.verts_toSubgraph] using (raw x).1
    · simpa only [P, walkVertices, Walk.support_reverse, List.mem_reverse, Walk.verts_toSubgraph] using (raw y).1

/-- Recover a host walk on the exact vertices and edges of a retained
graph. The projection has the same vertex and edge labels. -/
theorem receiver_walk_on_drawing_labels {L : Graph V (Sym2 V)} (host : L ≤ Graph.ofSimpleGraph G)
    (mapHost : L.toSimpleGraph →g G) (literal : ∀ x, mapHost x = x.val)
    {a b : V} (P : G.Walk a b) (sub : receiverLabelSubgraph P.toSubgraph ≤ L) :
    ∃ Q : L.toSimpleGraph.Walk ⟨a, sub.vertexSet_mono (P.mem_verts_toSubgraph.2 P.start_mem_support)⟩
        ⟨b, sub.vertexSet_mono (P.mem_verts_toSubgraph.2 P.end_mem_support)⟩,
      (Q.map mapHost).support = P.support ∧ (Q.map mapHost).edges = P.edges := by
  induction P with
  | nil =>
    exact ⟨.nil, by simp only [Walk.map_nil, Walk.support_nil, literal], rfl⟩
  | @cons a x b e P ih =>
    have transfer (B₁ B₂ : G.Subgraph) (below : B₁ ≤ B₂) :
        receiverLabelSubgraph B₁ ≤ receiverLabelSubgraph B₂ := by
      apply (Compatible.of_le_le (receiverLabelSubgraph_le B₁) (receiverLabelSubgraph_le B₂)).le_iff.2
      exact ⟨below.1, by
        rw [receiverLabelSubgraph_edgeSet, receiverLabelSubgraph_edgeSet]
        intro edge he
        induction edge using Sym2.inductionOn with
        | _ u v => exact B₂.mem_edgeSet.2 (below.2 (B₁.mem_edgeSet.1 he))⟩
    have pBelow : receiverLabelSubgraph P.toSubgraph ≤ L :=
      (transfer _ _ (show P.toSubgraph ≤ (Walk.cons e P).toSubgraph from le_sup_right)).trans sub
    obtain ⟨Q, support, edges⟩ := ih pBelow
    have hE : s(a, x) ∈ L.edgeSet := sub.edgeSet_mono (by
      rw [receiverLabelSubgraph_edgeSet, Walk.mem_edges_toSubgraph]
      exact List.mem_cons_self)
    have link := (host.isLink_iff hE).2 (show (Graph.ofSimpleGraph G).IsLink s(a, x) a x from
      ⟨rfl, G.mem_edgeSet.2 e⟩)
    have adj : L.toSimpleGraph.Adj ⟨a, link.left_mem⟩ ⟨x, link.right_mem⟩ :=
      ⟨fun h => e.ne (congrArg Subtype.val h), s(a, x), link⟩
    refine ⟨.cons adj Q, ?_, ?_⟩
    · simp only [Walk.map_cons, Walk.support_cons, literal, support]
    · simp only [Walk.map_cons, Walk.edges_cons, literal, edges]

/-- Split a labelled path at its first contact with a drawn guard.
Both walks use the original labels and edges of the input path. -/
theorem receiver_labelled_guard_split (F : SurfaceGraphDrawing S G)
    {a b : V} (P : G.Walk a b) (simple : P.IsPath) (C : Drawing S) (cSub : C.IsSubdrawing F.drawing)
    {D : Set S} (disc : IsClosed D) (rim : frontier D = C.U)
    (start : F.vertexPoint a ∈ interior D) (finish : F.vertexPoint b ∉ D) :
    ∃ z, ∃ (Q : G.Walk a z) (T : G.Walk z b),
      (Q.IsPath ∧ (GM11.walkDrawing F.drawing (F.walk Q)).U ⊆ D ∧
        (GM11.walkDrawing F.drawing (F.walk Q)).U ∩ frontier D = {F.vertexPoint z}) ∧
      T.IsPath ∧ Q.toSubgraph ≤ P.toSubgraph ∧ T.toSubgraph ≤ P.toSubgraph ∧
      (GM11.walkDrawing F.drawing (F.walk P)).U =
        (GM11.walkDrawing F.drawing (F.walk Q)).U ∪ (GM11.walkDrawing F.drawing (F.walk T)).U := by
  let W := GM11.walkDrawing F.drawing (F.walk P)
  have wSub : W.IsSubdrawing F.drawing := GM11.walkDrawing_isSubdrawing ..
  have wPath : W.IsPathBetween (F.vertexPoint a) (F.vertexPoint b) := by
    apply GM11.walkDrawing_isPathBetween
    rw [GraphWalk.IsSimple, F.walk_support]
    exact simple.support_nodup.map F.vertexPoint_injective
  obtain ⟨d, hd, Q, T, qSub, qPath, qD, qR, tSub, tPath, cover⟩ :=
    split_at_first_drawn_disc_contact wSub cSub disc rim wPath start finish
  let z := F.vertex.symm ⟨d, cSub.1 hd⟩
  have pos : F.vertexPoint z = d := congrArg Subtype.val (F.vertex.apply_symm_apply _)
  obtain ⟨U, uPath, uV, uE⟩ := F.path_of_subdrawing_with_edges (qSub.trans wSub)
    (a := a) (b := z) (by rwa [pos])
  obtain ⟨L, lPath, lV, lE⟩ := F.path_of_subdrawing_with_edges (tSub.trans wSub)
    (a := z) (b := b) (by rwa [pos])
  have qTrace : Q = GM11.walkDrawing F.drawing (F.walk U) :=
    Drawing.ext_of_V_E (uV.trans (receiver_drawn_walk_vertices F U).symm)
      (uE.trans (receiver_drawn_walk_edges F U).symm)
  have tTrace : T = GM11.walkDrawing F.drawing (F.walk L) :=
    Drawing.ext_of_V_E (lV.trans (receiver_drawn_walk_vertices F L).symm)
      (lE.trans (receiver_drawn_walk_edges F L).symm)
  refine ⟨z, U, L, ⟨uPath, qTrace ▸ qD, ?_⟩, lPath,
    receiver_drawn_walk_subgraph F U P (qTrace ▸ qSub),
    receiver_drawn_walk_subgraph F L P (tTrace ▸ tSub), qTrace ▸ tTrace ▸ cover⟩
  rw [← qTrace, rim, qR, pos]

/-- Trim an actual host path at the first contact with a registered
guard. The returned path follows the same host edges. -/
theorem receiver_trim_registered_host_path {L R : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (host : L ≤ Graph.ofSimpleGraph G) (rL : R ≤ L)
    {D : Set S} (closed : IsClosed D) (rim : frontier D = graphDrawingSubgraphU Γ R)
    (a b : L.vertexSet) (P : G.Walk a.val b.val) (simple : P.IsPath)
    (pL : receiverLabelSubgraph P.toSubgraph ≤ L)
    (start : (Γ.iso.vertexEquiv a).val ∈ interior D) (finish : (Γ.iso.vertexEquiv b).val ∉ D) :
    ∃ x : L.vertexSet, ∃ Q : G.Walk a.val x.val,
      Q.IsPath ∧ Q.toSubgraph ≤ P.toSubgraph ∧ receiverLabelSubgraph Q.toSubgraph ≤ L ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph Q.toSubgraph) ⊆ D ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph Q.toSubgraph) ∩ frontier D =
        {(Γ.iso.vertexEquiv x).val} := by
  obtain ⟨F, support, point, f, label, lower⟩ := receiver_surface_walks_on_host_labels Γ host
  have fInj : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((label x).symm.trans (h.trans (label y)))
  obtain ⟨Δ, trace, _, sub, _, _, _, _⟩ := GM09.GraphDrawing.ofSubgraph Γ rL
  obtain ⟨W, wV, wE⟩ := receiver_walk_on_drawing_labels host f label P pL
  -- The induced endpoints have the original labels; proof irrelevance identifies their memberships.
  have wPath : W.IsPath := (Walk.isPath_map_iff_of_injective fInj).1
    ((Walk.isPath_def _).2 (wV.symm ▸ simple.support_nodup))
  obtain ⟨x, T, _, ⟨hT, within, touch⟩, _, tLe, _, _⟩ :=
    receiver_labelled_guard_split F W wPath Δ.drawing (support.symm ▸ sub)
      closed (rim.trans trace.symm) ((point a).symm ▸ start) ((point b).symm ▸ finish)
  have back : (W.map f).toSubgraph = P.toSubgraph := by
    apply Subgraph.ext
    · exact ((W.map f).verts_toSubgraph).trans
        ((congrArg (fun list : List V => {v | v ∈ list}) wV).trans P.verts_toSubgraph.symm)
    · exact funext₂ fun u v => propext
        (Walk.adj_toSubgraph_iff_mem_edges.trans ((Iff.of_eq (congrArg (fun list : List (Sym2 V) => s(u, v) ∈ list) wE)).trans
          Walk.adj_toSubgraph_iff_mem_edges.symm))
  let Q := (T.map f).copy (label a) (label x)
  have copy : ∀ {u v u' v'} (P : G.Walk u v) (h : u = u') (h' : v = v'),
      (P.copy h h').toSubgraph = P.toSubgraph := by
    rintro _ _ _ _ P rfl rfl
    rfl
  have eq : Q.toSubgraph = (T.map f).toSubgraph := copy _ _ _
  have qLe : Q.toSubgraph ≤ P.toSubgraph := calc
    Q.toSubgraph = (T.map f).toSubgraph := eq
    _ = T.toSubgraph.map f := Walk.toSubgraph_map ..
    _ ≤ W.toSubgraph.map f := Subgraph.map_mono tLe
    _ = (W.map f).toSubgraph := (Walk.toSubgraph_map ..).symm
    _ = P.toSubgraph := back
  have qTrace : graphDrawingSubgraphU Γ (receiverLabelSubgraph Q.toSubgraph) =
      (GM11.walkDrawing F.drawing (F.walk T)).U := eq.symm ▸ (lower T).2
  exact ⟨x, Q, ((T.map f).isPath_copy _ _).2 (hT.map fInj), qLe, eq.symm ▸ (lower T).1,
    qTrace.symm ▸ within, by rw [qTrace, touch, point]⟩

/-- A crossing of a registered guard yields an actual common host
vertex of the path and guard circuit. -/
theorem receiver_registered_host_path_hits_guard {L R : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (host : L ≤ Graph.ofSimpleGraph G) (rL : R ≤ L)
    {D : Set S} (disc : IsClosedDisc D) (rim : frontier D = graphDrawingSubgraphU Γ R)
    (a b : L.vertexSet) (P : G.Walk a.val b.val) (simple : P.IsPath)
    (pL : receiverLabelSubgraph P.toSubgraph ≤ L)
    (start : (Γ.iso.vertexEquiv a).val ∈ interior D) (finish : (Γ.iso.vertexEquiv b).val ∉ D) :
    (walkVertices P ∩ R.vertexSet).Nonempty := by
  obtain ⟨x, Q, _, le, _, _, meet⟩ :=
    receiver_trim_registered_host_path Γ host rL disc.isClosed rim a b P simple pL start finish
  have atRim : (Γ.iso.vertexEquiv x).val ∈ frontier D := by
    have both : (Γ.iso.vertexEquiv x).val ∈
        graphDrawingSubgraphU Γ (receiverLabelSubgraph Q.toSubgraph) ∩ frontier D :=
      meet.symm ▸ mem_singleton _
    exact both.2
  have vertex : x.val ∈ R.vertexSet := (vertex_on_registered_rim Γ rL).1 (rim ▸ atRim)
  exact ⟨x.val, P.mem_verts_toSubgraph.1 (le.1 Q.end_mem_verts_toSubgraph), vertex⟩

/-- The inward edge of a drawn rail identifies exactly the first boundary
vertex seen from its inner terminal. The inward tail keeps every original
label and touches the cutting curve only at that vertex. -/
theorem receiver_tail_at_inward_rail_edge (F : SurfaceGraphDrawing S G)
    {a b c x y : V} (P : G.Walk a b) (simple : P.IsPath) (C : G.Walk c c)
    {D : Set S} (disc : IsClosed D)
    (rim : frontier D = (GM11.walkDrawing F.drawing (F.walk C)).U)
    (onRing : ∀ v, F.vertexPoint v ∈ frontier D ↔ v ∈ C.toSubgraph.verts)
    (start : F.vertexPoint a ∈ interior D) (finish : F.vertexPoint b ∉ D)
    (contact : IsDrawingPath (Drawing.inf F.drawing
      (GM11.walkDrawing F.drawing (F.walk C)) (GM11.walkDrawing F.drawing (F.walk P))))
    (separated : ∀ ⦃u v⦄, P.toSubgraph.Adj u v → u ∉ C.toSubgraph.verts → v ∉ C.toSubgraph.verts →
      (F.vertexPoint u ∈ interior D ↔ F.vertexPoint v ∈ interior D))
    (xRim : x ∈ C.toSubgraph.verts) (yIn : F.vertexPoint y ∈ interior D) (edge : P.toSubgraph.Adj x y) :
    ∃ Q : G.Walk a x, Q.IsPath ∧ Q.toSubgraph ≤ P.toSubgraph ∧
      (GM11.walkDrawing F.drawing (F.walk Q)).U ⊆ D ∧
      (GM11.walkDrawing F.drawing (F.walk Q)).U ∩ frontier D = {F.vertexPoint x} := by
  let I : Set V := {v | F.vertexPoint v ∈ interior D}
  let R := GM11.walkDrawing F.drawing (F.walk C)
  let W := GM11.walkDrawing F.drawing (F.walk P)
  have rSub : R.IsSubdrawing F.drawing := GM11.walkDrawing_isSubdrawing ..
  have wSub : W.IsSubdrawing F.drawing := GM11.walkDrawing_isSubdrawing ..
  have wPath : W.IsPathBetween (F.vertexPoint a) (F.vertexPoint b) := by
    apply GM11.walkDrawing_isPathBetween
    rw [GraphWalk.IsSimple, F.walk_support]
    exact simple.support_nodup.map F.vertexPoint_injective
  obtain ⟨d, hd, T, tSub, tPath, tD, tR⟩ := first_drawn_disc_contact wSub rSub disc rim wPath start finish
  have dv := rSub.1 hd
  let z := F.vertex.symm ⟨d, dv⟩
  have zpoint : F.vertexPoint z = d := congrArg Subtype.val (F.vertex.apply_symm_apply ⟨d, dv⟩)
  obtain ⟨Q, pathQ, qV, qE⟩ := F.path_of_subdrawing_with_edges (tSub.trans wSub)
    (a := a) (b := z) (by rwa [zpoint])
  have qTrace : T = GM11.walkDrawing F.drawing (F.walk Q) := by
    apply Drawing.ext_of_V_E
    · rw [qV, receiver_drawn_walk_vertices F Q]
    · rw [qE, receiver_drawn_walk_edges F Q]
  have qLe : Q.toSubgraph ≤ P.toSubgraph :=
    receiver_drawn_walk_subgraph F Q P (qTrace ▸ tSub)
  have zRim : z ∈ C.toSubgraph.verts :=
    (onRing z).1 (zpoint.symm ▸ rim.symm ▸ R.V_subset_U hd)
  have yRim : y ∉ C.toSubgraph.verts := fun hy => ((onRing y).2 hy).2 yIn
  obtain ⟨u, v, J, _, meet⟩ := F.exact_path_of_drawn_intersection rSub wSub C P
    (receiver_drawn_walk_vertices F C) (receiver_drawn_walk_edges F C)
    (receiver_drawn_walk_vertices F P) (receiver_drawn_walk_edges F P) contact
  have meetRev : J.toSubgraph = C.toSubgraph ⊓ P.reverse.toSubgraph := by rwa [Walk.toSubgraph_reverse]
  have contactRev (v : V) : v ∈ J.support ↔ v ∈ P.reverse.support ∧ v ∈ C.toSubgraph.verts := by
    rw [← J.mem_verts_toSubgraph, meetRev, Subgraph.verts_inf, mem_inter_iff,
      ← P.reverse.mem_verts_toSubgraph, and_comm]
  obtain ⟨k, _, l, _, _, unique⟩ := unique_inward_edge_of_rail P.reverse simple.reverse
    J (meetRev ▸ inf_le_right) C.toSubgraph.verts I contactRev
    (fun hb => hb.elim (fun h => finish (interior_subset h))
      (fun h => finish (disc.frontier_subset ((onRing b).2 h))))
    ⟨start, fun h => ((onRing a).2 h).2 start⟩
    (by
      intro u v eu hu hv
      change F.vertexPoint u ∈ interior D ↔ F.vertexPoint v ∈ interior D
      exact separated (Walk.toSubgraph_reverse P ▸ eu) hu hv)
  have xEq := (unique x xRim y ⟨yIn, yRim⟩ (Walk.toSubgraph_reverse P ▸ edge)).1
  have zEq : z = k := by
    have ne : z ≠ a := fun h => ((onRing z).2 zRim).2 (h.symm ▸ start)
    let w := Q.reverse.getVert 1
    have length : 0 < Q.reverse.length := Walk.not_nil_iff_lt_length.1
      (Q.reverse.not_nil_of_ne ne)
    have eQrev : Q.reverse.toSubgraph.Adj z w := by
      simpa only [Walk.getVert_zero, Nat.zero_add, w] using
        (Q.reverse.toSubgraph_adj_getVert (i := 0) length)
    have e : G.Adj z w := Q.reverse.toSubgraph.adj_sub eQrev
    have onQ : w ∈ Q.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse]
      exact Q.reverse.getVert_mem_support 1
    have inT : F.vertexPoint w ∈ T.U :=
      T.V_subset_U (qV.symm ▸ mem_image_of_mem F.vertexPoint onQ)
    have noRim : w ∉ C.toSubgraph.verts := by
      intro hw
      have hit : F.vertexPoint w ∈ T.U ∩ R.U := ⟨inT, rim ▸ (onRing w).2 hw⟩
      rw [tR, mem_singleton_iff, ← zpoint] at hit
      exact e.ne (F.vertexPoint_injective hit).symm
    have inD : F.vertexPoint w ∈ interior D := by
      by_contra no
      exact noRim ((onRing w).1 ⟨subset_closure (tD inT), no⟩)
    have eP : P.reverse.toSubgraph.Adj z w := by
      rw [Walk.toSubgraph_reverse] at eQrev ⊢
      exact qLe.2 eQrev
    exact (unique z zRim w ⟨inD, noRim⟩ eP).1
  have eq : z = x := zEq.trans xEq.symm
  clear xEq zEq
  subst x
  exact ⟨Q, pathQ, qLe, qTrace ▸ tD, by rw [← qTrace, rim, tR, zpoint]⟩

omit [T2Space S] in
/-- The union of registered routes retains exactly their drawn edges
and vertices in the original joint drawing. -/
theorem receiver_draw_walk_union {I : Type} {L : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (host : L ≤ Graph.ofSimpleGraph G) (a b : I → V) (P : ∀ i, G.Walk (a i) (b i))
    (reg : ∀ i, receiverLabelSubgraph (P i).toSubgraph ≤ L) :
    let H := receiverLabelSubgraph (⨆ i, (P i).toSubgraph)
    H ≤ L ∧
      graphDrawingSubgraphU Γ H = ⋃ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (P i).toSubgraph) := by
  intro H
  have verts : H.vertexSet = ⋃ i, (receiverLabelSubgraph (P i).toSubgraph).vertexSet := by
    change (⨆ i, (P i).toSubgraph).verts = ⋃ i, (P i).toSubgraph.verts
    rw [Subgraph.verts_iSup]
  have edges : H.edgeSet = ⋃ i, (receiverLabelSubgraph (P i).toSubgraph).edgeSet := by
    change (receiverLabelSubgraph (⨆ i, (P i).toSubgraph)).edgeSet = _
    simp only [receiverLabelSubgraph_edgeSet, Subgraph.edgeSet_iSup]
  refine ⟨(Compatible.of_le_le (receiverLabelSubgraph_le _) host).le_iff.2
    ⟨verts.symm ▸ iUnion_subset (fun i => (reg i).vertexSet_mono),
      edges.symm ▸ iUnion_subset (fun i => (reg i).edgeSet_mono)⟩, ?_⟩
  ext x
  simp only [graphDrawingSubgraphU, verts, edges, mem_union, mem_iUnion]
  constructor
  · rintro (⟨u, ⟨i, hi⟩, hu⟩ | ⟨e, ⟨i, hi⟩, he⟩)
    · exact ⟨i, Or.inl ⟨u, hi, hu⟩⟩
    · exact ⟨i, Or.inr ⟨e, hi, he⟩⟩
  · rintro ⟨i, ⟨u, hi, hu⟩ | ⟨e, hi, he⟩⟩
    · exact Or.inl ⟨u, ⟨i, hi⟩, hu⟩
    · exact Or.inr ⟨e, ⟨i, hi⟩, he⟩

/-- Run the receiver linkage in the union of the chosen stems and guard
circuits, keeping the edges available to the linkage fixed. -/
theorem receiver_guarded_links_on_walks [Finite V] {t q : ℕ}
    (sources : Fin t ↪ V) (targets : Fin q ↪ V) (active : t ≤ q)
    (a : Fin t → V) (b : Fin q → V) (c : Fin q → V)
    (P : ∀ i, G.Walk (sources i) (a i)) (Q : ∀ i, G.Walk (targets i) (b i))
    (C : ∀ i, G.Walk (c i) (c i))
    (apartP : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (apartQ : Pairwise fun i j => Disjoint (walkVertices (Q i)) (walkVertices (Q j)))
    (apartC : Pairwise fun i j => Disjoint (walkVertices (C i)) (walkVertices (C j)))
    (meetsP : ∀ i j, (walkVertices (P i) ∩ walkVertices (C j)).Nonempty)
    (meetsQ : ∀ i j, (walkVertices (C i) ∩ walkVertices (Q j)).Nonempty) :
    let N := (⨆ i, (P i).toSubgraph) ⊔ (⨆ i, (Q i).toSubgraph) ⊔ (⨆ i, (C i).toSubgraph)
    ∃ L : SourceLinkage N.spanningCoe (range sources) (range targets), ∀ i : range sources,
      walkVertices (L.walk i) ∩ range sources = {i.val} ∧
      walkVertices (L.walk i) ∩ range targets = {L.finish i} := by
  intro N
  have connected {x y : V} (W : G.Walk x y) (below : W.toSubgraph ≤ N) :
      (N.spanningCoe.induce (walkVertices W)).Connected := by
    let W' := W.transfer N.spanningCoe (fun e he => by
      induction e using Sym2.inductionOn with
      | _ u v =>
        exact N.spanningCoe.mem_edgeSet.2 (below.2 (Walk.adj_toSubgraph_iff_mem_edges.2 he)))
    have supp : walkVertices W' = walkVertices W := by
      change {v | v ∈ W'.support} = _
      rw [Walk.support_transfer]
      rfl
    exact supp ▸ W'.connected_induce_support
  have pLe (i : Fin t) : (P i).toSubgraph ≤ N :=
    (le_iSup (fun j => (P j).toSubgraph) i).trans (le_sup_left.trans le_sup_left)
  have qLe (i : Fin q) : (Q i).toSubgraph ≤ N :=
    (le_iSup (fun j => (Q j).toSubgraph) i).trans (le_sup_right.trans le_sup_left)
  have cLe (i : Fin q) : (C i).toSubgraph ≤ N :=
    (le_iSup (fun j => (C j).toSubgraph) i).trans le_sup_right
  have size : (range sources).ncard = t := by
    rw [← image_univ, ncard_image_of_injective _ sources.injective, ncard_univ, Nat.card_fin]
  let e : Fin (range sources).ncard ≃ Fin t := finCongr size
  exact link_receiver_ports_through_guards _ _ (size.symm ▸ active)
    (fun i => walkVertices (P (e i))) (fun j => walkVertices (Q j)) (fun j => walkVertices (C j))
    (fun i => connected _ (pLe (e i))) (fun j => connected _ (qLe j)) (fun j => connected _ (cLe j))
    (fun _ _ ne => apartP (e.injective.ne ne)) apartQ apartC
    (fun i => ⟨sources (e i), (P (e i)).start_mem_support, mem_range_self _⟩)
    (fun j => ⟨targets j, (Q j).start_mem_support, mem_range_self _⟩)
    (fun i j => meetsP (e i) j) meetsQ

/-- Select enough planted entrances whose geometric cycle order agrees
with the prescribed slot order. The other entrances remain available
as vertices of the linking graph. -/
theorem receiver_ordered_target_subsequence (Ω : CyclicPerm V) {n k : ℕ}
    (large : k * k < n) (slot : Fin n ↪ V) (onRim : ∀ i, slot i ∈ Ω.bar) :
    ∃ select : Fin (k + 1) ↪ Fin n, StrictMono select ∧
      ((∀ ⦃i j l⦄, i < j → j < l →
        Ω.IsClockwise3 (slot (select i)) (slot (select j)) (slot (select l))) ∨
      (∀ ⦃i j l⦄, i < j → j < l →
        Ω.IsClockwise3 (slot (select l)) (slot (select j)) (slot (select i)))) := by
  classical
  let first : Fin n := ⟨0, by omega⟩
  obtain ⟨L, _, covered, _, order⟩ := Ω.exists_isClockwiseSeq_of_subset_bar
    (show range slot ⊆ Ω.bar from range_subset_iff.2 onRim) (mem_range_self first)
  let place (i : Fin n) := L.idxOf (slot i)
  have atPlace (i : Fin n) : place i < L.length := by
    have hm : slot i ∈ {v | v ∈ L} := covered.symm ▸ mem_range_self i
    exact List.idxOf_lt_length_of_mem hm
  have label (i : Fin n) : L[place i]'(atPlace i) = slot i := List.getElem_idxOf (atPlace i)
  have inj : Function.Injective place := by
    intro i j h
    apply slot.injective
    exact (label i).symm.trans ((show L[place i]'(atPlace i) = L[place j]'(atPlace j) by simp only [h]).trans (label j))
  have cw {i j l : Fin n} (hij : place i < place j) (hjl : place j < place l) :
      Ω.IsClockwise3 (slot i) (slot j) (slot l) := by
    have h := (Ω.mem_interval_of_lt order hij hjl (atPlace l)).2
    rwa [label i, label j, label l] at h
  obtain ⟨select, inc, h⟩ := receiver_port_monotone_subsequence large place inj
  exact ⟨select, inc, h.imp (fun h _ _ _ ij jl => cw (h ij) (h jl))
    (fun h _ _ _ ij jl => cw (h jl) (h ij))⟩

omit [TopologicalSpace S] [T2Space S] in
/-- In the drawn routing graph choose enough candidate feet with the
catalogue's slot order, then link all active ports to those feet. Each
route is kept both as a simple walk and as the same labelled graph path
for the cyclic-order lemma. -/
theorem receiver_choose_ordered_guard_links [Finite V] {N : Neighborhood V (Sym2 V)}
    {H : G.Subgraph} (labels : N.G = receiverLabelSubgraph H) {A : Set V}
    {n k : ℕ} (large : k * k < n) (active : A.ncard ≤ k + 1)
    (a : Fin A.ncard ↪ A) (foot : Fin n ↪ V) (footRim : ∀ i, foot i ∈ N.Ω₀.bar)
    (insideGraph : A ⊆ H.verts)
    (x : Fin A.ncard → V) (y : Fin n → V) (z : Fin (k + 1) → V)
    (P : ∀ i, H.spanningCoe.Walk (a i).val (x i))
    (Q : ∀ i, H.spanningCoe.Walk (foot i) (y i)) (C : ∀ i, H.spanningCoe.Walk (z i) (z i))
    (apartP : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (apartQ : Pairwise fun i j => Disjoint (walkVertices (Q i)) (walkVertices (Q j)))
    (apartC : Pairwise fun i j => Disjoint (walkVertices (C i)) (walkVertices (C j)))
    (meetsP : ∀ i j, (walkVertices (P i) ∩ walkVertices (C j)).Nonempty)
    (meetsQ : ∀ i j, (walkVertices (C i) ∩ walkVertices (Q j)).Nonempty) :
    ∃ select : Fin (k + 1) ↪ Fin n, StrictMono select ∧
      ((∀ ⦃i j l⦄, i < j → j < l →
        N.Ω₀.IsClockwise3 (foot (select i)) (foot (select j)) (foot (select l))) ∨
      (∀ ⦃i j l⦄, i < j → j < l →
        N.Ω₀.IsClockwise3 (foot (select l)) (foot (select j)) (foot (select i)))) ∧
      ∃ L : SourceLinkage H.spanningCoe A (range (select.trans foot)),
        (∀ u : A, walkVertices (L.walk u) ∩ A = {u.val} ∧
          walkVertices (L.walk u) ∩ range (select.trans foot) = {L.finish u}) ∧
        ∃ paths : A → Graph V (Sym2 V),
          (∀ u : A, IsGraphPathWithEnds N.G (paths u) u.val (L.finish u) ∧
            (paths u).vertexSet = walkVertices (L.walk u)) ∧
          Pairwise fun u v => Disjoint (paths u).vertexSet (paths v).vertexSet := by
  classical
  obtain ⟨select, inc, order⟩ := receiver_ordered_target_subsequence N.Ω₀ large foot footRim
  obtain ⟨L, contacts⟩ := link_receiver_ports_through_guards A (range (select.trans foot)) active
    (fun i => walkVertices (P i)) (fun j => walkVertices (Q (select j))) (fun i => walkVertices (C i))
    (fun i => (P i).connected_induce_support) (fun j => (Q (select j)).connected_induce_support)
    (fun i => (C i).connected_induce_support) apartP (fun _ _ ne => apartQ (select.injective.ne ne)) apartC
    (fun i => ⟨(a i).val, (P i).start_mem_support, (a i).property⟩)
    (fun j => ⟨foot (select j), (Q (select j)).start_mem_support, mem_range_self j⟩)
    meetsP (fun i j => meetsQ i (select j))
  have literal {u v : V} (e : H.spanningCoe.Adj u v) : N.G.IsLink s(u, v) u v := by
    have edge : s(u, v) ∈ (receiverLabelSubgraph H).edgeSet := by
      rw [receiverLabelSubgraph_edgeSet, H.mem_edgeSet]
      exact e
    rw [labels]
    exact ((receiverLabelSubgraph_le H).isLink_iff edge).2
      ⟨rfl, G.mem_edgeSet.2 (H.adj_sub e)⟩
  have inH (u : A) (v : V) (hv : v ∈ (L.walk u).support) : v ∈ N.G.vertexSet := by
    rw [labels]
    change v ∈ H.verts
    by_cases trivialPath : (L.walk u).Nil
    · rw [Walk.nil_iff_support_eq.1 trivialPath, List.mem_singleton] at hv
      exact hv.symm ▸ insideGraph u.property
    · obtain ⟨e, he, hvE⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil trivialPath).1 hv
      induction e using Sym2.inductionOn with
      | _ r s =>
        have edge : H.Adj r s := H.spanningCoe.mem_edgeSet.1 ((L.walk u).edges_subset_edgeSet he)
        rcases Sym2.mem_iff.1 hvE with rfl | rfl
        · exact H.edge_vert edge
        · exact H.edge_vert edge.symm
  choose paths isPath pathV _ using fun u =>
    receiver_path_of_walk (L.walk u) (L.isPath u) (inH u) (fun _ _ _ e => literal e)
  exact ⟨select, inc, order, L, contacts, paths, fun u => ⟨isPath u, pathV u⟩, fun u v ne => by
    change Disjoint (paths u).vertexSet (paths v).vertexSet
    rw [pathV u, pathV v]
    exact L.disjoint ne⟩

/-- Append the reserved inward continuations to the matched guard links.
A continuation can meet the routing graph only at its own entrance. -/
theorem receiver_extend_gateway_linkage {A : Set V} {q : ℕ} {H : G.Subgraph}
    (foot leaf : Fin q ↪ V) (L : SourceLinkage H.spanningCoe A (range foot))
    (T : ∀ i, G.Walk (foot i) (leaf i)) (paths : ∀ i, (T i).IsPath)
    (apart : Pairwise fun i j => Disjoint (walkVertices (T i)) (walkVertices (T j)))
    (confined : ∀ i, walkVertices (T i) ∩ H.verts ⊆ {foot i})
    (point : ∀ x : A, L.finish x ∈ H.verts) :
    ∃ (matchSlot : A ↪ Fin q) (P : ∀ x : A, G.Walk x.val (leaf (matchSlot x))),
      (∀ x, foot (matchSlot x) = L.finish x) ∧
      (∀ x, (P x).IsPath ∧ walkVertices (P x) ⊆ walkVertices (L.walk x) ∪ walkVertices (T (matchSlot x))) ∧
      Pairwise fun x y => Disjoint (walkVertices (P x)) (walkVertices (P y)) := by
  classical
  choose slot eq using L.finish_mem
  have slotInj : Function.Injective slot := by
    intro x y same
    by_contra ne
    have sameEnd : L.finish x = L.finish y :=
      (eq x).symm.trans ((congrArg foot same).trans (eq y))
    exact disjoint_left.1 (L.disjoint ne) (L.walk x).end_mem_support
      (sameEnd.symm ▸ (L.walk y).end_mem_support)
  let into : H.spanningCoe →g G := ⟨id, fun e => H.adj_sub e⟩
  let Q (x : A) := (L.walk x).map into
  have qSupport (x : A) : (Q x).support = (L.walk x).support := by
    change ((L.walk x).map into).support = _
    rw [Walk.support_map]
    change List.map id (L.walk x).support = _
    exact List.map_id _
  have qIn (x : A) : walkVertices (Q x) ⊆ H.verts := by
    intro v hv
    rw [show v ∈ walkVertices (Q x) ↔ v ∈ (Q x).support from Iff.rfl, qSupport] at hv
    by_cases trivialPath : (L.walk x).Nil
    · have h := Walk.nil_iff_support_eq.1 trivialPath
      rw [h, List.mem_singleton] at hv
      have same : x.val = L.finish x := Walk.Nil.eq trivialPath
      exact hv.symm ▸ same.symm ▸ point x
    · obtain ⟨e, he, hvE⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil trivialPath).1 hv
      induction e using Sym2.inductionOn with
      | _ u w =>
        have edge : H.Adj u w := H.spanningCoe.mem_edgeSet.1 ((L.walk x).edges_subset_edgeSet he)
        rcases Sym2.mem_iff.1 hvE with rfl | rfl
        · exact H.edge_vert edge
        · exact H.edge_vert edge.symm
  let P (x : A) := (Q x).append ((T (slot x)).copy (eq x) rfl)
  have support (x : A) : walkVertices (P x) ⊆ walkVertices (L.walk x) ∪ walkVertices (T (slot x)) := by
    intro v hv
    change v ∈ ((Q x).append ((T (slot x)).copy (eq x) rfl)).support at hv
    rw [Walk.support_append, List.mem_append, qSupport, Walk.support_copy] at hv
    exact hv.imp id List.mem_of_mem_tail
  have pairs (x y : A) (ne : x ≠ y) :
      Disjoint (walkVertices (L.walk x)) (walkVertices (T (slot y))) := by
    refine disjoint_left.2 fun v hv ht => ?_
    have hv' : v ∈ (Q x).support := qSupport x |>.symm ▸ hv
    have hit : v = foot (slot y) := confined (slot y) ⟨ht, qIn x hv'⟩
    exact disjoint_left.1 (L.disjoint ne) hv ((hit.trans (eq y)).symm ▸ (L.walk y).end_mem_support)
  refine ⟨⟨slot, slotInj⟩, P, eq, ?_, ?_⟩
  · intro x
    refine ⟨append_isPath ((L.isPath x).map Function.injective_id) ((Walk.isPath_copy ..).2 (paths (slot x))) ?_, support x⟩
    intro v hv ht
    rw [Walk.support_copy] at ht
    have same : v = foot (slot x) := confined (slot x) ⟨ht, qIn x hv⟩
    exact same.trans (eq x)
  · intro x y ne
    refine (disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨L.disjoint ne, pairs x y ne⟩,
      disjoint_union_right.2 ⟨(pairs y x ne.symm).symm, apart (slotInj.ne ne)⟩⟩).mono (support x) (support y)

end Paper2.HighTangle
