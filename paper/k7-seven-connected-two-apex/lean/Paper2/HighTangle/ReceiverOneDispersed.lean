module

public import Paper2.HighTangle.HighTangleAssembly
public import Paper2.HighTangle.ReceiverCatalogueMinor
public import Paper2.HighTangle.ReceiverCombedObstruction
public import Paper2.HighTangle.ReceiverCutAssembly
public import Paper2.HighTangle.ReceiverGatewayBank
public import Paper2.HighTangle.ReceiverReconstructedObstruction
public import Paper2.HighTangle.ReceiverToeGeometry
import Paper2.HighTangle.FanPrefixTrace
import Paper2.Join

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

private theorem receiver_vertex_trace_in_collar {V S : Type} [TopologicalSpace S]
    {K L : Graph V (Sym2 V)} (Γ : GraphDrawing K S) (Δ : GraphDrawing L S)
    (trace : ∀ R ≤ K, graphDrawingSubgraphU Δ R = graphDrawingSubgraphU Γ R)
    (v : V) (hv : v ∈ K.vertexSet) :
    graphDrawingVertexSet Δ v = graphDrawingVertexSet Γ v := by
  have h := trace (singleVertexSubgraph K v) (singleVertexSubgraph_le hv)
  simpa [graphDrawingSubgraphU] using h

private theorem receiver_disc_image_interior {X : Type} [TopologicalSpace X] [T2Space X]
    (surface : IsClosedSurface X) {A : Set X} (closed : IsClosedDisc A)
    {f : X → ℂ} (inj : InjOn f A) (imageClosed : IsClosedDisc (f '' A))
    (boundary : discBd (f '' A) = f '' discBd A) :
    interior (f '' A) = f '' interior A := by
  have a : interior A = A \ discBd A := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd surface closed, closed.isClosed.frontier_eq,
      sdiff_sdiff_cancel_left interior_subset]
  rw [interior_eq_discInt_complex imageClosed]
  change (f '' A) \ discBd (f '' A) = _
  rw [boundary, a, InjOn.image_sdiff_subset inj (discBd_subset _)]

private theorem receiver_ball_side {X : Type} [TopologicalSpace X] [T2Space X]
    (surface : IsClosedSurface X) (sphere : IsSphere X) {A : Set X} (hA : IsClosedDisc A) :
    interior (interior A)ᶜ = Aᶜ := by
  obtain ⟨closed, bd⟩ := sphere_exterior_disc surface sphere hA
  have f₀ := GM14.IsClosedDisc.frontier_eq_discBd surface hA
  have f₁ := GM14.IsClosedDisc.frontier_eq_discBd surface closed
  have eq : interior (interior A)ᶜ = (interior A)ᶜ \ discBd (interior A)ᶜ := by
    rw [← f₁, closed.isClosed.frontier_eq, sdiff_sdiff_cancel_left interior_subset]
  rw [eq, bd, ← f₀, hA.isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨h, h'⟩ hx
    exact h' ⟨hx, h⟩
  · exact fun h => ⟨fun hi => h (interior_subset hi), fun hi => h hi.1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Proposition 4.3. A single dispersed apex in the cleared spherical
cut forces the two-apex conclusion. -/
theorem one_dispersed_in_cleared_cut {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) : OneDispersedInClearedCut := by
  classical
  intro faces
  obtain ⟨depth, _, findMinor⟩ := k7_minor_of_matched_receiver_society ext.KNTWlarge_minor
  obtain ⟨p₀, q₀, hp₀, hq₀, comb⟩ := receiver_comb_and_split_at_inward_ports ext.GST2022 40
  let p := 2 * p₀ + 1
  let q := q₀ + 1
  let obstructionRings := 82 * (p + 2 * q + 15)
  have pLarge : 5 ≤ p := by omega
  have qLarge : 3 ≤ q := by omega
  have ringsLarge : 25 ≤ obstructionRings := by dsimp [obstructionRings]; omega
  obtain ⟨k, _, reduce⟩ := receiver_reduce_selected_cut ext obstructionRings ringsLarge
  let rings := 2 * obstructionRings + 1
  let slots := q₀ * q₀ + 1
  let guards := slots + 1
  let protectedSize := ((6 * k) ^ 2 + 6 * (6 * k) + 12) + ((q - 1) ^ 2 + 6 * (q - 1) + 12) + 3
  let bound := 3 * (40 + q) + (2 * (depth + 1) + 2 * 12 + 4) * (2 * (depth + 1) + 4)
  obtain ⟨_, base, column, J, fJ, catalogue, slot, slotLeft, slotRight, slotMono, embed, d, m, _, plant⟩ :=
    receiver_plant_protected_catalogue ext.DT2014_rooted faces rings guards slots protectedSize bound
      (by dsimp [slots]; omega) (by dsimp [protectedSize]; omega) le_rfl
  let : Finite J := fJ
  refine ⟨d, m, ?_⟩
  intro n a₁ u₁ b h G T A₀ cut conn free clearCut θ t dist metric order a ha clearOther dispersed
  let H := delete G {a}
  let X := ↥({a}ᶜ : Set (Fin n))
  let surface := sphereSpace_isClosedSurface
  let sphere := sphereSpace_isSphere
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphere).2
  obtain ⟨copy, discs, planted, root, _, leaf, K, E, Γ, ν, φ, closed, nested, _, marked, bagInside,
    contacts, _, hK, hE, rim, allV, allE, edgeApart, exteriorDisc, drawn, rimMeet, positions, boundaryOrder,
    nestedE, enough, circuits, protectedPath, core, coreLabels, tops, stems, stemData, stemApart,
    stemAvoid, _, feet, prefixes, suffixes, stemSplit, placedStems, meetsGuards⟩ :=
      plant cut clearCut metric order a ha clearOther dispersed
  let f := cut.cleared_core_in_apex_deletion clearCut ha
  have fInj := cut.cleared_core_in_apex_deletion_injective clearCut ha
  have fLabels (u : cut.coreDrawing.SurvivingVertices clearCut.drawing) : f u = core.label u :=
    Subtype.ext (coreLabels u).symm
  let rid := receiverCutRing rings guards
  let last := Fin.last (rings + 1 + guards)
  let central := discs rid
  let guard := discs last
  have cutIn : rid < last := by
    change rings + 1 < rings + 1 + guards
    dsimp [guards, slots]
    omega
  have guardIn : guard ⊆ interior central := nested cutIn
  have guardDisc : IsClosedDisc guard := closed last
  let : Nonempty SphereSpace := ⟨(guardDisc.isOArc_discBd.some 1).val⟩
  have connH : IsKConnected 6 H := by
    simpa only [ncard_singleton] using IsKConnected.delete conn (S := {a}) (by rw [ncard_singleton]; decide)
  have deg := minDegree_of_connected connH
  rcases reduce conn a E Γ hK hE allV allE edgeApart rim exteriorDisc drawn rimMeet positions boundaryOrder
      protectedSize (by dsimp [protectedSize]; omega) (by dsimp [protectedSize]; omega) enough nestedE with
    result | ⟨U, M, trunc, edgesU, nonemptyU, nestedU, obstruction⟩
  · exact result
  obtain ⟨T', N, P, C, drawnHost, e, firstDisc, trunc', nest, kIn, nIn, host, uHost, rest, unionV, unionE,
    _, shared, hole, clear, firstClosed, firstIn, kDisjoint, maps, _, eCont, eInj, traceK, traceN, _, ν₀, ξ₀,
    νOrder, νPoints, oldOutside⟩ :=
    receiver_draw_obstructed_truncation surface deg trunc edgesU nonemptyU nestedU Γ hK hE allV allE edgeApart rim
      central exteriorDisc drawn rimMeet positions boundaryOrder
  let K₀ := subgraphUnion (Graph.ofSimpleGraph H) K M.G
  let L := subgraphUnion (Graph.ofSimpleGraph H) K₀ N.G
  let holeSet := e '' P.Δ₀
  have K₀host : K₀ ≤ Graph.ofSimpleGraph H := subgraphUnion_le hK (trunc.2.1.trans hE)
  have K₀L : K₀ ≤ L := le_subgraphUnion_left K₀host (nIn.trans host)
  have eWithin : e '' P.Δ ⊆ firstDisc := image_subset_iff.2 maps
  have kAway := kDisjoint.mono_right (interior_mono eWithin)
  have guardAway : Disjoint guard (interior (e '' P.Δ)) := by
    refine disjoint_left.2 fun x hx hi => ?_
    have ori : x ∈ (interior central)ᶜ := firstIn (eWithin (interior_subset hi))
    exact ori (guardIn hx)
  obtain ⟨wit⟩ := receiver_obstruction_paths obstruction
  obtain ⟨chains, nChains, original, originalPath, originalSupport, originalEdges, distinctEnds, markedEnds⟩ :=
    wit.literalChains uHost
  let : Finite chains.index := chains.finiteIndex
  have labelsFinite : wit.labels.ncard ≤ 80 := by
    rw [← markedEnds]
    exact (ncard_union_le _ _).trans (by
      have rangeLe (f : chains.index → X) : (range f).ncard ≤ Nat.card chains.index := by
        rw [← image_univ, ← ncard_univ]
        exact ncard_image_le
      have x := rangeLe chains.first
      have y := rangeLe chains.last
      omega)
  let labelledVertices : Set L.vertexSet := {v | v.val ∈ wit.labels}
  let forbiddenPoints := (fun v : L.vertexSet => (drawnHost.iso.vertexEquiv v).val) '' labelledVertices
  have nForbidden : forbiddenPoints.ncard ≤ 80 :=
    (ncard_image_le (hs := Set.toFinite labelledVertices)).trans
      ((ncard_le_ncard_of_injOn Subtype.val (fun _ hv => hv) Subtype.val_injective.injOn).trans labelsFinite)
  obtain ⟨R₀, cycle₀, bound₀⟩ := circuits last cutIn.le
  obtain ⟨Z, sizeZ, zConn, zInside⟩ := protectedPath
  obtain ⟨A, start, finish, avoidJ, noEdge, access, capIn, capApart, compassPos⟩ :=
    receiver_assemble_selected_annulus surface sphere ext.DKW2012 ext.DS2003 deg drawnHost Γ host rest kIn
      unionV unionE traceK pLarge qLarge (by dsimp [p]; exact odd_two_mul_add_one p₀) P nIn C nest e
      eCont eInj traceN hole clear shared kAway guardDisc guardAway cycle₀.1
      ((GM14.IsClosedDisc.frontier_eq_discBd surface guardDisc).symm.trans bound₀) Z zConn
      (fun v hv => (zInside v hv).2) protectedSize sizeZ (by dsimp [protectedSize]; omega)
      forbiddenPoints (Set.toFinite _) nForbidden
  have avoidCompass : Disjoint (range chains.first ∪ range chains.last) A.compass.verts := by
    refine disjoint_left.2 fun x hx hc => ?_
    obtain ⟨hv, outside⟩ := avoidJ ⟨x, hc⟩
    have marked : x ∈ wit.labels := markedEnds ▸ hx
    exact outside ⟨⟨x, hv⟩, marked, rfl⟩
  have clearNeighbours (x : _) (hx : x ∈ range chains.first ∪ range chains.last) :
      ∀ v ∈ A.compass.verts, ¬ H.Adj x v :=
    noEdge x (fun hxL => ⟨⟨x, hxL⟩, (show x ∈ wit.labels from markedEnds ▸ hx), rfl⟩)
  have oldMeet (i j : chains.index) (ne : i ≠ j) :
      walkVertices (original i) ∩ walkVertices (original j) ⊆
        {chains.first i, chains.last i} ∩ {chains.first j, chains.last j} := by
    rw [originalSupport, originalSupport]
    exact chains.meetings i j ne
  obtain ⟨W, out, inside, ports, path, cover, common, active, ⟨pieces⟩, labels, meet,
    cutApart, onRing, outAway, vInside, contained, incident, rail, exits⟩ :=
    comb (show p₀ ≤ p by omega) (show q₀ ≤ q by omega) A chains.first chains.last original nChains
      originalPath chains.nontrivial distinctEnds oldMeet avoidCompass clearNeighbours start finish
  have knownLabels (i : chains.index) : walkVertices (W i) ∩ wit.labels =
      {chains.first i, chains.last i} := by
    have eq := labels i
    rw [markedEnds] at eq
    exact eq
  obtain ⟨forest, leaves⟩ := wit.combed_forest chains W path knownLabels meet
  have pout : ports ⊆ out.verts := common ▸ inter_subset_left
  have pin : ports ⊆ inside.verts := common ▸ inter_subset_right
  choose next newSide nextSide nextRail nextUnique using exits
  have innerEdge (x : ports) : inside.Adj x.val (next x) := (nextUnique x _).2 rfl
  obtain ⟨outForest, portBound⟩ := receiver_cut_exterior_forest
    (cover ▸ (le_sup_left : out ≤ out ⊔ inside)) forest leaves pout next newSide
    (fun x => (cover ▸ (le_sup_right : inside ≤ out ⊔ inside)).2 (innerEdge x))
  have incidentPort {u v} (edge : inside.Adj u v) : u ∉ ports ∨ v ∉ ports :=
    (incident edge).imp (fun hu hp => disjoint_left.1 outAway (pout hp) hu)
      (fun hv hp => disjoint_left.1 outAway (pout hp) hv)
  obtain ⟨below, drawing, toPlane, inverse, noRest, contPlane, injPlane, invCont, invId, chamber,
    chamberInterior, trace, confinement, point, coordinates⟩ :=
      receiver_draw_combed_shore surface sphere access host rest unionE hole capApart clear shared
        onRing pin vInside (fun {_ _} h => incidentPort h)
  have compassNew : receiverLabelSubgraph A.compass ≤ N.G := by
    have outside (v : A.compass.verts) : v.val ∉ K₀.vertexSet := by
      intro hv
      obtain ⟨hL, loc⟩ := compassPos v
      exact disjoint_left.1 oldOutside
        (graphDrawingVertexSet_subset_subgraphU_of_mem drawnHost hv ⟨hL, rfl⟩) (interior_mono eWithin loc)
    refine (Compatible.of_le_le access.compassLe nIn).le_iff.2 ⟨?_, ?_⟩
    · intro v hv
      have coverV : v ∈ K₀.vertexSet ∪ N.G.vertexSet := access.compassLe.vertexSet_mono hv
      exact coverV.resolve_left (outside ⟨v, hv⟩)
    · intro u hu
      obtain ⟨x, y, link⟩ := (receiverLabelSubgraph A.compass).exists_isLink_of_mem_edgeSet hu
      have edge := access.compassLe.isLink_mono link
      have inL := edge.edge_mem
      rw [edgeSet_subgraphUnion K₀host (nIn.trans host)] at inL
      rcases inL with hc | hn
      · exact (outside ⟨x, link.left_mem⟩ ((K₀L.isLink_iff hc).2 edge).left_mem).elim
      · exact hn
  have oldWitness : (⨆ i, (original i).toSubgraph) ≤ receiverHostSubgraph uHost := by
    refine iSup_le fun i => ⟨?_, ?_⟩
    · intro v hv
      have support : v ∈ walkVertices (original i) := (original i).mem_verts_toSubgraph.1 hv
      exact ((chains.path i).le.trans (wit.path (chains.parent i)).le).vertexSet_mono
        (originalSupport i ▸ support)
    · intro u v e'
      have walked : s(u, v) ∈ (original i).edgeSet :=
        Walk.mem_edgeSet.2 (Walk.adj_toSubgraph_iff_mem_edges.1 e')
      have he : s(u, v) ∈ (chains.chain i).edgeSet := originalEdges i ▸ walked
      have higher := ((chains.path i).le.trans (wit.path (chains.parent i)).le).edgeSet_mono he
      exact (uHost.isLink_iff higher).2
        ⟨rfl, H.mem_edgeSet.2 ((original i).toSubgraph.adj_sub e')⟩
  have compactInN : receiverLabelSubgraph inside ≤ N.G :=
    receiver_cut_below_new_collar uHost trunc'.1 trunc'.2.1 trunc'.2.2.1 oldWitness compassNew
      ((cover ▸ (le_sup_right : inside ≤ out ⊔ inside)).trans contained) noRest
  have traceInFirst : graphDrawingSubgraphU drawnHost (receiverLabelSubgraph inside) ⊆ firstDisc := by
    rw [traceN _ compactInN]
    exact image_subset_iff.2 (maps.mono_left
      ((graphDrawingSubgraphU_subset_drawing_U P.Γ _).trans (P.U_subset.trans sdiff_subset)))
  obtain ⟨small, smallBound, F, subdivision, dF, port, _, portLabels, fPoints, fTrace, fConfinement,
    ⟨fNext, fNextOut, fNextEdge⟩, _, _, smallWalks⟩ := pieces.draw_inside drawing confinement
      (cover ▸ (le_sup_right : inside ≤ out ⊔ inside)) cutApart
      (fun x => ⟨next x, fun h => newSide x (pout h), nextUnique x⟩)
  let c : Fin small ↪ _ := subdivision.vertex.trans ⟨Subtype.val, Subtype.val_injective⟩
  have junctionCoverage : wit.labels ⊆ out.verts ∪ range c := by
    rw [← markedEnds]
    apply pieces.retains_junctions
    intro j hj
    obtain ⟨x, y, _, hx, hy, _, _⟩ := smallWalks ⟨j, hj⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  let cap := (interior firstDisc)ᶜ
  obtain ⟨hcap, bdCap⟩ := sphere_exterior_disc surface sphere firstClosed
  have capInside : cap ⊆ interior access.disc :=
    (compl_subset_compl.2 (interior_mono eWithin)).trans capIn
  have centralIn : central ⊆ cap := by
    intro x hx hi
    have hb := rimMeet ⟨hx, firstIn (interior_subset hi)⟩
    have front := GM14.IsClosedDisc.frontier_eq_discBd surface exteriorDisc
    exact (front.symm ▸ hb : x ∈ frontier (interior central)ᶜ).2 (interior_mono firstIn hi)
  have centralInside : central ⊆ interior access.disc := centralIn.trans capInside
  have capDomain : cap ⊆ (interior holeSet)ᶜ := fun _ hc hh =>
    disjoint_left.1 capApart (interior_subset (capInside hc)) (interior_subset hh)
  obtain ⟨planeCap, planeCapBd⟩ := coordinates cap capDomain hcap
  have capFit : toPlane '' cap ⊆ interior (toPlane '' access.disc) :=
    chamberInterior.symm ▸ image_mono capInside
  have capInterior : interior (toPlane '' cap) = toPlane '' firstDiscᶜ :=
    (receiver_disc_image_interior surface hcap (injPlane.mono capDomain) planeCap planeCapBd).trans
      (congrArg (image toPlane) (receiver_ball_side surface sphere firstClosed))
  have offCap : Disjoint dF.U (interior (toPlane '' cap)) := by
    refine disjoint_left.2 fun z hz hc => ?_
    obtain ⟨x, hx, eq⟩ := trace ▸ fTrace hz
    obtain ⟨y, hy, eq'⟩ := capInterior ▸ hc
    have hyDom : y ∈ (interior holeSet)ᶜ :=
      capDomain (show y ∉ interior firstDisc from fun h => hy (interior_subset h))
    exact hy ((injPlane (clear (graphDrawingSubgraphU_subset_drawing_U drawnHost _ hx)) hyDom
      (eq.trans eq'.symm)) ▸ traceInFirst hx)
  have capBoundary : discBd (toPlane '' cap) = toPlane '' discBd firstDisc :=
    planeCapBd.trans (congrArg (image toPlane) bdCap)
  have circleDomain : discBd firstDisc ⊆ (interior holeSet)ᶜ := by
    rw [← bdCap]
    exact (discBd_subset _).trans capDomain
  obtain ⟨newChart, newOrder⟩ := receiver_transport_toe_circle νOrder contPlane invCont invId
    circleDomain capBoundary
  have νInjective : InjOn (toPlane ∘ ν₀) U.Ω.bar := by
    intro x hx y hy eq
    have e' := injPlane (circleDomain (νOrder.1 x hx)) (circleDomain (νOrder.1 y hy)) eq
    exact graphDrawingVertexSet_inj drawnHost ((νPoints x hx).symm ▸ mem_singleton (ν₀ x))
      (e'.symm ▸ (νPoints y hy).symm ▸ mem_singleton (ν₀ y))
  obtain ⟨toes, toeRange, toeOrder⟩ :=
    receiver_enumerate_toes U.Ω (T := U.Ω.bar ∩ wit.labels) inter_subset_left wit.toeLower
  have toeMember (i) : toes i ∈ U.Ω.bar ∩ wit.labels := by
    have h : toes i ∈ range toes := ⟨i, rfl⟩
    rwa [toeRange] at h
  have toeBar (i) : toes i ∈ U.Ω.bar := (toeMember i).1
  have toePosition (i) : ∃ hv : toes i ∈ L.vertexSet,
      (drawnHost.iso.vertexEquiv ⟨toes i, hv⟩).val = ν₀ (toes i) := by
    have h : ν₀ (toes i) ∈ graphDrawingVertexSet drawnHost (toes i) :=
      (νPoints _ (toeBar i)).symm ▸ mem_singleton _
    obtain ⟨hp, eq⟩ := h
    exact ⟨hp, eq⟩
  have toeOutside (i) : toes i ∉ out.verts := by
    obtain ⟨hv, loc⟩ := toePosition i
    have onCap : ν₀ (toes i) ∈ cap :=
      discBd_subset _ (bdCap.symm ▸ νOrder.1 _ (toeBar i))
    exact fun h => disjoint_left.1 outAway h
      (access.inside ⟨_, hv⟩ (loc.symm ▸ capInside onCap))
  have compactToe (i) : ∃ v, c v = toes i :=
    (junctionCoverage (toeMember i).2).resolve_left (toeOutside i)
  choose toeLabel hToe using compactToe
  let toeCompact : _ ↪ Fin small := ⟨toeLabel, fun i j h =>
    toes.injective ((hToe i).symm.trans ((congrArg c h).trans (hToe j)))⟩
  have capPoints (i) : dF.pt (toeCompact i) = toPlane (ν₀ (toes i)) := by
    obtain ⟨hv, loc⟩ := point (subdivision.vertex (toeCompact i))
    obtain ⟨old, orig⟩ := toePosition i
    have same : (⟨c (toeCompact i), hv⟩ : L.vertexSet) = ⟨toes i, old⟩ := Subtype.ext (hToe i)
    exact (fPoints (toeCompact i)).trans (loc.trans (congrArg toPlane
      ((congrArg (fun v => (drawnHost.iso.vertexEquiv v).val) same).trans orig)))
  have onCap (i) : dF.pt (toeCompact i) ∈ discBd (toPlane '' cap) :=
    (capPoints i).symm ▸ capBoundary.symm ▸ mem_image_of_mem toPlane (νOrder.1 _ (toeBar i))
  have alternating i j l (hi : 0 < i) (hij : i < j) (hjl : j < l) :
      PairsCrossOn (discBd (toPlane '' cap))
        (dF.pt (toeCompact 0)) (dF.pt (toeCompact j)) (dF.pt (toeCompact i)) (dF.pt (toeCompact l)) := by
    simp only [capPoints]
    exact receiver_registered_toe_crosses newOrder νInjective toes toeBar toeOrder i j l hi hij hjl
  have portOff (x : ports) : dF.pt (port x) ∉ toPlane '' cap := by
    obtain ⟨hv, loc⟩ := point (subdivision.vertex (port x))
    have hR : (drawnHost.iso.vertexEquiv ⟨x.val, access.centreLe.vertexSet_mono (onRing x.property)⟩).val ∈
        frontier access.disc := access.centreTrace.symm ▸ graphDrawingVertexSet_subset_subgraphU_of_mem
      drawnHost (onRing x.property) ⟨_, rfl⟩
    intro hz
    obtain ⟨y, hy, eq⟩ := hz
    have same := injPlane (capDomain hy) (clear (drawnHost.drawing.V_subset_U (drawnHost.iso.vertexEquiv ⟨_, hv⟩).2))
      (eq.trans ((fPoints (port x)).trans loc))
    have h := same ▸ capInside hy
    have vEq : (⟨c (port x), hv⟩ : L.vertexSet) =
        ⟨x.val, access.centreLe.vertexSet_mono (onRing x.property)⟩ := Subtype.ext (portLabels x)
    exact hR.2 (vEq ▸ h)
  obtain ⟨m', bound', R, r, plane, rebuilt, align, planeInside, neighbours, graph, nestedRebuilt, hasObstruction⟩ :=
    receiver_reconstruct_obstruction wit chains W knownLabels meet pieces common c (fun v => (subdivision.vertex v).2)
      port portLabels junctionCoverage
      (fun j => by obtain ⟨x, y, Q, hx, hy, hQ, _, hs⟩ := smallWalks j; exact ⟨x, y, Q, hx, hy, hQ, hs⟩)
      (fun x => ⟨next x, nextUnique x⟩) (fun x => ⟨fNext x, fNextOut x, fNextEdge x⟩)
      (depth := depth) toes toeCompact hToe toeOutside toeRange toeOrder dF planeCap capFit fConfinement
      onCap alternating offCap portOff
  have toeCount : (U.Ω.bar ∩ wit.labels).ncard - 3 + 3 ≤ 12 := by
    have := wit.toeBound
    omega
  have smallEnough : small ≤ 3 * (40 + q) := smallBound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add nChains active))
  have room : m' ≤ bound := bound'.trans (Nat.add_le_add smallEnough
    (Nat.mul_le_mul_right _ (by omega)))
  let l : ports ↪ out.verts := ⟨fun x => ⟨x.val, pout x.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun v : out.verts => v.val) h)⟩
  let oldDrawing := cut.coreDrawing.restrictDrawing clearCut.subdrawing
  obtain ⟨model, modelBag⟩ := receiver_selected_catalogue_in_host planted copy f fInj
  let root' := (⟨Prod.mk copy, fun _ _ h => congrArg Prod.snd h⟩ : J ↪ Fin (faces + 1) × J).trans
    (root.trans ⟨f, fInj⟩)
  have marked' (u : J) : root' u ∈ model.bag u ∧ G.Adj a (root' u).val := by
    refine ⟨(modelBag u).symm ▸ mem_image_of_mem f (marked (copy, u)).1, ?_⟩
    exact (marked (copy, u)).2
  let leaf' := leaf.trans ⟨f, fInj⟩
  let foot' := feet.trans ⟨f, fInj⟩
  have contact' (i : Fin slots) : ∃ v ∈ model.bag (slot i), H.Adj (leaf' i) v := by
    obtain ⟨v, hv, he⟩ := contacts i
    exact ⟨f v, (modelBag (slot i)).symm ▸ mem_image_of_mem f hv, f.map_adj he⟩
  let barred := ⋃ u, model.bag u
  have whereCore (v : cut.coreDrawing.SurvivingVertices clearCut.drawing)
      (hv : oldDrawing.vertexPoint v ∈ interior central) :
      ∃ hL : f v ∈ L.vertexSet, (drawnHost.iso.vertexEquiv ⟨f v, hL⟩).val = oldDrawing.vertexPoint v := by
    have hK' : f v ∈ K.vertexSet := (fLabels v).symm ▸ core.strict v hv
    have hL := kIn.vertexSet_mono hK'
    have trace := receiver_vertex_trace_in_collar Γ drawnHost traceK (f v) hK'
    rw [graphDrawingVertexSet_eq_singleton drawnHost hL, graphDrawingVertexSet_eq_singleton Γ hK'] at trace
    have same : (⟨f v, hK'⟩ : K.vertexSet) = ⟨core.label v, core.strict v hv⟩ :=
      Subtype.ext (fLabels v)
    exact ⟨hL, (singleton_eq_singleton_iff.1 trace).trans
      ((congrArg (fun z => (Γ.iso.vertexEquiv z).val) same).trans (core.point v (core.strict v hv)))⟩
  have whereBag (v : L.vertexSet) (hv : v.val ∈ barred) :
      (drawnHost.iso.vertexEquiv v).val ∈ interior guard := by
    obtain ⟨u, h⟩ := mem_iUnion.1 hv
    obtain ⟨w, hw, eq⟩ := modelBag u ▸ h
    have pt := bagInside u w hw
    obtain ⟨hL, loc⟩ := whereCore w (interior_mono (guardIn.trans interior_subset) pt)
    have same : v = ⟨f w, hL⟩ := Subtype.ext eq.symm
    have loc' := (congrArg (fun z => (drawnHost.iso.vertexEquiv z).val) same).trans loc
    exact loc'.symm ▸ pt
  have outBags (u : J) : Disjoint out.verts (model.bag u) := by
    refine disjoint_left.2 fun v hv hm => ?_
    obtain ⟨w, hw, rfl⟩ := modelBag u ▸ hm
    obtain ⟨hL, _⟩ := whereCore w (interior_mono (guardIn.trans interior_subset) (bagInside u w hw))
    exact disjoint_left.1 outAway hv (access.inside ⟨f w, hL⟩
      (interior_mono (access.guardInside.trans interior_subset)
        (whereBag ⟨f w, hL⟩ (mem_iUnion.2 ⟨u, hm⟩))))
  let previous : Fin (rings + 1 + guards + 1) := ⟨rings + guards, by omega⟩
  have enoughGuards : q₀ ≤ q₀ * q₀ := Nat.le_mul_self _
  let guardIndex (j : Fin q) : Fin (rings + 1 + guards + 1) :=
    ⟨rings + guards - q₀ + j.val, by have := j.isLt; dsimp [q]; omega⟩
  have giCut (j : Fin q) : rid < guardIndex j := by
    change rings + 1 < rings + guards - q₀ + j.val
    dsimp [guards, slots]
    omega
  have giLast (j : Fin q) : guardIndex j < last := by
    change rings + guards - q₀ + j.val < rings + 1 + guards
    have := j.isLt
    dsimp [q] at this
    omega
  have giMono : StrictMono guardIndex := fun _ _ h => Nat.add_lt_add_left h _
  have giprev : guardIndex (Fin.last q₀) = previous := Fin.ext (by
    change rings + guards - q₀ + q₀ = rings + guards
    dsimp [guards, slots]
    omega)
  have eachGuard (j : Fin q) : ∃ C : ReceiverGuardCycle drawnHost H, C.disc = discs (guardIndex j) := by
    obtain ⟨Rj, cyclej, bd⟩ := circuits (guardIndex j) (giCut j).le
    obtain ⟨C, hC, _⟩ := receiver_guard_cycle_of_circuit host kIn cyclej (closed (guardIndex j))
      (bd.trans (traceK Rj cyclej.1).symm)
    exact ⟨C, hC⟩
  choose guardCycle guardCycleDisc using eachGuard
  have guardNest (i j : Fin q) (lt : i < j) :
      (guardCycle j).disc ⊆ interior (guardCycle i).disc := by
    rw [guardCycleDisc, guardCycleDisc]
    exact nested (giMono lt)
  have guardCentral (i : Fin q) : (guardCycle i).disc ⊆ interior access.disc := by
    rw [guardCycleDisc]
    exact (nested (giCut i)).trans (interior_subset.trans centralInside)
  have lastWithin : guard ⊆ interior (guardCycle (Fin.last q₀)).disc := by
    rw [guardCycleDisc]
    exact nested (giLast _)
  let pre (i : Fin slots) := (prefixes i).map f
  let post (i : Fin slots) := (suffixes i).map f
  have split (i : Fin slots) : (stems i).map f = (pre i).append (post i) := by
    rw [stemSplit i, Walk.map_append]
  have simpleStem (i : Fin slots) : ((pre i).append (post i)).IsPath :=
    split i ▸ (stemData i).1.map fInj
  have verticesMap {x y} (Q : (cut.coreDrawing.restrictGraph clearCut.drawing).Walk x y) :
      walkVertices (Q.map f) = f '' walkVertices Q := by
    ext v
    change v ∈ (Q.map f).support ↔ _
    rw [Walk.support_map, List.mem_map]
    rfl
  have apartStem : Pairwise fun i j => Disjoint (walkVertices ((pre i).append (post i)))
      (walkVertices ((pre j).append (post j))) := by
    intro i j ne
    rw [← split i, ← split j, verticesMap, verticesMap]
    exact (Set.disjoint_image_iff fInj).2 (stemApart ne)
  have preIn (i : Fin slots) : oldDrawing.walkTrace (prefixes i) ⊆ interior central := by
    have full := (stemData i).2
    rw [stemSplit i, oldDrawing.walkTrace_append] at full
    exact subset_union_left.trans full
  have postIn (i : Fin slots) : oldDrawing.walkTrace (suffixes i) ⊆ interior central :=
    (placedStems i).2.2.trans (interior_subset.trans (by
      apply nested
      change rings + 1 < rings + guards
      dsimp [guards, slots]
      omega))
  have preDrawing (i : Fin slots) := core.walk_on_host hK f fLabels (prefixes i) (preIn i)
  have postDrawing (i : Fin slots) := core.walk_on_host hK f fLabels (suffixes i) (postIn i)
  have preTrace (i : Fin slots) :
      graphDrawingSubgraphU drawnHost (receiverLabelSubgraph (pre i).toSubgraph) = oldDrawing.walkTrace (prefixes i) :=
    (traceK _ (preDrawing i).1).trans (preDrawing i).2
  have tailTrace (i : Fin slots) :
      graphDrawingSubgraphU drawnHost (receiverLabelSubgraph (post i).toSubgraph) = oldDrawing.walkTrace (suffixes i) :=
    (traceK _ (postDrawing i).1).trans (postDrawing i).2
  have prefixLocation (i : Fin slots) : graphDrawingSubgraphU drawnHost (receiverLabelSubgraph (pre i).toSubgraph) ⊆
      interior access.disc \ interior guard := by
    rw [preTrace]
    exact fun _ hz => ⟨centralInside (interior_subset (preIn i hz)), ((placedStems i).1 hz).2⟩
  have prefixRim (i : Fin slots) : graphDrawingSubgraphU drawnHost (receiverLabelSubgraph (pre i).toSubgraph)
      ∩ frontier guard = { (drawnHost.iso.vertexEquiv
        ⟨foot' i, ((preDrawing i).1.trans kIn).vertexSet_mono (pre i).end_mem_verts_toSubgraph⟩).val } := by
    have origLoc := oldDrawing.vertex_mem_walkTrace (prefixes i) (prefixes i).end_mem_support
    obtain ⟨_, pt⟩ := whereCore (feet i) (preIn i origLoc)
    rw [preTrace, (placedStems i).2.1]
    exact congrArg singleton pt.symm
  have suffixLocation (i : Fin slots) :
      graphDrawingSubgraphU drawnHost (receiverLabelSubgraph (post i).toSubgraph) ⊆
        interior (guardCycle (Fin.last q₀)).disc := by
    rw [tailTrace, guardCycleDisc, giprev]
    exact (placedStems i).2.2
  have stemMeets (i : Fin q) (j : Fin slots) :
      (walkVertices (guardCycle i).walk ∩ walkVertices (pre j)).Nonempty := by
    obtain ⟨v, hv, hbd⟩ := meetsGuards j (guardIndex i) (giCut i) (giLast i)
    have inPre := oldDrawing.vertex_mem_walkTrace (prefixes j) hv
    have pathMem : f v ∈ walkVertices (pre j) := verticesMap _ ▸ mem_image_of_mem _ hv
    have hV := (whereCore v (preIn j inPre)).choose
    have hpt := (whereCore v (preIn j inPre)).choose_spec
    have graphLoc : graphDrawingVertexSet drawnHost (f v) ⊆
        graphDrawingSubgraphU drawnHost (receiverLabelSubgraph (guardCycle i).walk.toSubgraph) := by
      rw [← (guardCycle i).frontier_eq, guardCycleDisc, graphDrawingVertexSet_eq_singleton drawnHost hV,
        singleton_subset_iff, hpt]
      exact hbd
    have on := mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU drawnHost (guardCycle i).le hV graphLoc
    exact ⟨f v, (guardCycle i).walk.mem_verts_toSubgraph.1 on, pathMem⟩
  have tailAvoids (i : Fin slots) : Disjoint (walkVertices (post i)) barred := by
    rw [verticesMap]
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ h
    obtain ⟨u, hu⟩ := mem_iUnion.1 h
    obtain ⟨w, hw, eq⟩ := modelBag u ▸ hu
    have vs : v ∈ (stems i).support :=
      (stemSplit i).symm ▸ Walk.support_subset_support_append_right (prefixes i) (suffixes i) hv
    exact disjoint_left.1 (stemAvoid i (copy, u))
      vs (fInj eq ▸ hw)
  obtain ⟨bank, _, bankRim, bankRural, footRim, bankPoint, bankChart, bankAt, bankOrder, bankInj,
    gate, links, linkData, linkApart, selection, chosen, assignedGate, selectionMono, selectionOrder,
    routes, routeData, routeApart⟩ :=
    receiver_gateway_bank access host guardDisc guardCycle guardNest guardCentral lastWithin active
      (show q₀ * q₀ < slots from Nat.lt_succ_self _) rail onRing outAway
      (fun x => ⟨next x, (nextSide x).1, nextRail x⟩) (f ∘ tops) foot' leaf' pre post simpleStem apartStem
      (fun i => (preDrawing i).1.trans kIn) (fun i => (postDrawing i).1.trans kIn)
      prefixLocation prefixRim suffixLocation stemMeets whereBag tailAvoids
  let marks (j : Fin slots) : Option (Fin m') := if h : ∃ i, gate i = j then some (r h.choose) else none
  have assigned (i : ports) : marks (gate i) = some (r i) := by
    have h : ∃ x, gate x = gate i := ⟨i, rfl⟩
    simp only [marks, dite_eq_left h, gate.injective h.choose_spec]
  have chamberDomain : access.disc ⊆ (interior holeSet)ᶜ :=
    fun _ h hd => disjoint_left.1 capApart h (interior_subset hd)
  obtain ⟨_, chamberBoundary⟩ := coordinates access.disc chamberDomain access.closedDisc
  have compactRim : IsCompact (discBd access.disc) := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd surface access.closedDisc]
    exact access.closedDisc.isCompact.of_isClosed_subset isClosed_frontier
      access.closedDisc.isClosed.frontier_subset
  obtain ⟨planeChart, planeOrder, planeInj⟩ := receiver_bank_source_chart compactRim toPlane contPlane
    (injPlane.mono chamberDomain) chamberBoundary bankPoint bankChart bankOrder bankInj
  obtain ⟨startPort, allPorts, startOrder⟩ := receiver_enumerate_cyclic_set bank.Ω
    (T := ports) (bankRim.symm ▸ Subset.rfl)
  have startIn (i : Fin ports.ncard) : startPort i ∈ ports :=
    (Set.ext_iff.mp allPorts (startPort i)).mp (mem_range_self i)
  let markPort : Fin ports.ncard ↪ ports :=
    ⟨fun i => ⟨startPort i, startIn i⟩, fun _ _ eq => startPort.injective (congrArg Subtype.val eq)⟩
  have allMarks : Function.Surjective markPort := by
    intro x
    have hx : x.val ∈ range startPort := by
      rw [allPorts]
      exact x.property
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Subtype.ext hi⟩
  let markR := markPort.trans r
  let chosenPorts := markPort.trans chosen
  have marksInside : plane.U ⊆ interior (toPlane '' access.disc) ∪ range (plane.pt ∘ markR) := by
    intro z hz
    rcases planeInside hz with hi | ⟨v, ⟨x, rfl⟩, rfl⟩
    · exact Or.inl hi
    · obtain ⟨i, rfl⟩ := allMarks x
      exact Or.inr (mem_range_self i)
  have samePoint (i : Fin ports.ncard) :
      plane.pt (markR i) = (toPlane ∘ bankPoint) (startPort i) := by
    let x := markPort i
    obtain ⟨hV, pos⟩ := point (subdivision.vertex (port x))
    have hv' : x.val ∈ L.vertexSet := portLabels x ▸ hV
    have pe := bankAt ⟨x.val, hv'⟩
    have same : (⟨c (port x), hV⟩ : L.vertexSet) = ⟨x.val, hv'⟩ := Subtype.ext (portLabels x)
    refine (align x).trans ((fPoints (port x)).trans (pos.trans ?_))
    exact congrArg toPlane ((congrArg (fun z => (drawnHost.iso.vertexEquiv z).val) same).trans pe.symm)
  have selectedGate (x : ports) : gate x = selection (chosen x) :=
    congrArg (fun g : ports ↪ Fin slots => g x) assignedGate
  have markAssigned (i : Fin slots) (v : Fin m') (hv : marks i = some v) :
      ∃ j, selection (chosenPorts j) = i ∧ markR j = v := by
    by_cases h : ∃ x, gate x = i
    · have eq : r h.choose = v := by simpa only [marks, dite_eq_left h, Option.some.injEq] using hv
      obtain ⟨j, hj⟩ := allMarks h.choose
      exact ⟨j, (congrArg (selection ∘ chosen) hj).trans
        ((selectedGate h.choose).symm.trans h.choose_spec), (congrArg r hj).trans eq⟩
    · simp only [marks, dite_eq_right h, reduceCtorEq] at hv
  have routePath (i : Fin ports.ncard) : IsGraphPathWithEnds bank.G (routes (markPort i)) (startPort i)
      (foot' (selection (chosenPorts i))) := by
    change IsGraphPathWithEnds bank.G (routes (markPort i)) (markPort i).val
      (foot' (selection (chosen (markPort i))))
    rw [← selectedGate]
    exact (routeData (markPort i)).1
  have startsOnRim (i : Fin ports.ncard) : startPort i ∈ bank.Ω.bar := by
    rw [bankRim]
    exact startIn i
  have registration := receiver_gateway_polygonal_registration base column slotMono slotLeft slotRight
    chamber plane markR marks marksInside bankRural startPort startsOnRim (fun i j l => startOrder i j l)
    (toPlane ∘ bankPoint) planeChart planeOrder planeInj samePoint foot' selection selectionMono
    (fun i => footRim (selection i)) selectionOrder chosenPorts markAssigned
    (routes ∘ markPort) routePath (fun _ _ ne => routeApart (markPort.injective.ne ne))
  have exactlyExterior (x : ports) : walkVertices (links x) ∩ out.verts = {x.val} :=
    subset_antisymm (linkData x).2.1 (singleton_subset_iff.2 ⟨(links x).start_mem_support, pout x.property⟩)
  obtain ⟨actual, labelActual⟩ := receiver_realize_matched_catalogue a out l R r model root' marked'
    outBags slot gate leaf' contact' marks assigned registration (embed m' room R marks) links
    (fun x => (linkData x).1) linkApart exactlyExterior
    (fun x u => (linkData x).2.2.mono_right (subset_iUnion (fun u => model.bag u) u))
  choose nextR awayR adjacencyR using neighbours
  exact (free (findMinor a out.coe R l r rebuilt graph nestedRebuilt hasObstruction actual labelActual
    outForest portBound nextR awayR adjacencyR)).elim

/-- Theorem 4.9, the high-tangle conclusion in the Paper 2 obligations. -/
theorem theorem_4_9 (D : ArrangementProjection) (ext : HighTangleExternalInputs D)
    (sphere : SphereOnlyTangle D) (surgery : VortexSurgery D) : HighTangleConclusion :=
  high_tangle_of_one_dispersed D ext sphere surgery (one_dispersed_in_cleared_cut ext)

end Paper2.HighTangle
