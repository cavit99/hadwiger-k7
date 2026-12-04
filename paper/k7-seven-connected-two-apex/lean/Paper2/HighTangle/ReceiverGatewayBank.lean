module

public import Paper2.HighTangle.ReceiverAnnulusAssembly
public import Paper2.HighTangle.ReceiverGatewayAssembly
public import Paper2.HighTangle.ReceiverPlantedCatalogue
public import Paper2.HighTangle.ReceiverCylinderRegistration
public import Paper2.HighTangle.ReceiverPolygonalRegistration
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section9
import GraphMinor.GM06.Section2Dual
import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM16.LineImageEmbedding
import GraphMinor.GM16.RectangularLines

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.GM16 GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V} {L : Graph V (Sym2 V)}
variable {Γ : GraphDrawing L SphereSpace}

/-- A selected guard is carried with its original host cycle and its
registered spherical boundary. -/
structure ReceiverGuardCycle (Γ : GraphDrawing L SphereSpace) (G : SimpleGraph V) where
  disc : Set SphereSpace
  closed : IsClosedDisc disc
  base : V
  walk : G.Walk base base
  cycle : walk.IsCycle
  le : receiverLabelSubgraph walk.toSubgraph ≤ L
  frontier_eq : frontier disc = graphDrawingSubgraphU Γ (receiverLabelSubgraph walk.toSubgraph)

/-- Lower a planted core guard along the exact labels of its selected
collar. -/
theorem receiver_guard_cycle_of_registered_core {U : Type} {J : SimpleGraph U}
    {D : SurfaceGraphDrawing SphereSpace J} {cut guard : Set SphereSpace}
    (core : ReceiverRegisteredCore J D Γ cut) (host : L ≤ Graph.ofSimpleGraph G)
    (f : J →g G) (labels : ∀ v, f v = core.label v)
    {a : U} (P : J.Walk a a) (cycle : P.IsCycle) (disc : IsClosedDisc guard)
    (rim : frontier guard = D.walkTrace P) (within : D.walkTrace P ⊆ interior cut) :
    ∃ C : ReceiverGuardCycle Γ G, C.disc = guard ∧ C.walk.toSubgraph = (P.map f).toSubgraph := by
  obtain ⟨le, trace⟩ := core.walk_on_host host f labels P within
  have inj : Function.Injective f := fun u v eq =>
    core.label.injective ((labels u).symm.trans (eq.trans (labels v)))
  exact ⟨⟨guard, disc, f a, P.map f, cycle.map inj, le, rim.trans trace.symm⟩, rfl, rfl⟩

/-- A selected guard circuit is already given on literal host labels.
Recover its simple cycle without losing its vertex, edge or trace sets. -/
theorem receiver_guard_cycle_of_circuit {K R : Graph V (Sym2 V)}
    (host : L ≤ Graph.ofSimpleGraph G) (kL : K ≤ L) (circuit : IsGraphCircuit K R)
    {D : Set SphereSpace} (disc : IsClosedDisc D) (trace : frontier D = graphDrawingSubgraphU Γ R) :
    ∃ C : ReceiverGuardCycle Γ G, C.disc = D ∧ receiverLabelSubgraph C.walk.toSubgraph = R := by
  obtain ⟨rK, a, W, simple, positive, vertices, edges⟩ := circuit
  have rL := rK.trans kL
  have rH := rL.trans host
  have lower {u v : V} (P : Surface.GraphWalk R u v) :
      ∃ Q : G.Walk u v, Q.support = P.support ∧ Q.edges = P.edges := by
    induction P with
    | nil _ => exact ⟨.nil, rfl, rfl⟩
    | @cons x y z e h P ih =>
      obtain ⟨Q, qV, qE⟩ := ih
      have link := h.mono rH
      rw [Graph.ofSimpleGraph_isLink] at link
      refine ⟨.cons (G.mem_edgeSet.1 (link.1 ▸ link.2)) Q, ?_, ?_⟩
      · exact congrArg (List.cons x) qV
      · change s(x, y) :: Q.edges = e :: P.edges
        rw [link.1, qE]
  obtain ⟨U, uV, uE⟩ := lower W
  have paths : U.IsCycle := by
    have nr : U ≠ .nil := by
      intro h
      rw [GraphWalk.length, ← uE, h, Walk.edges_nil, List.length_nil] at positive
      omega
    exact (Walk.isCycle_def U).2
      ⟨(Walk.isTrail_def U).2 (uE.symm ▸ simple.2), nr, (congrArg List.tail uV).symm ▸ simple.1⟩
  have sameV : (receiverLabelSubgraph U.toSubgraph).vertexSet = R.vertexSet := by
    change U.toSubgraph.verts = _
    rw [Walk.verts_toSubgraph, uV, vertices]
  have sameE : (receiverLabelSubgraph U.toSubgraph).edgeSet = R.edgeSet := by
    rw [receiverLabelSubgraph_edgeSet, edges]
    ext e
    rw [U.mem_edges_toSubgraph, uE]
    rfl
  have compat := Compatible.of_le_le (receiverLabelSubgraph_le U.toSubgraph) rH
  have same : receiverLabelSubgraph U.toSubgraph = R := le_antisymm
    (compat.le_iff.2 ⟨sameV.subset, sameE.subset⟩)
    (compat.symm.le_iff.2 ⟨sameV.symm.subset, sameE.symm.subset⟩)
  exact ⟨⟨D, disc, a, U, paths, same.symm ▸ rL, same.symm ▸ trace⟩, rfl, same⟩

private theorem ReceiverGuardCycle.registered_point (C : ReceiverGuardCycle Γ G)
    {v : V} (hv : v ∈ C.walk.support) :
    (Γ.iso.vertexEquiv ⟨v, C.le.vertexSet_mono (C.walk.mem_verts_toSubgraph.2 hv)⟩).val ∈ frontier C.disc := by
  rw [C.frontier_eq]
  exact graphDrawingVertexSet_subset_subgraphU_of_mem Γ (C.walk.mem_verts_toSubgraph.2 hv) ⟨_, rfl⟩

private theorem receiver_guard_paths_disjoint {q : ℕ} (C : Fin q → ReceiverGuardCycle Γ G)
    (nested : ∀ i j, i < j → (C j).disc ⊆ interior (C i).disc) :
    Pairwise fun i j => Disjoint (walkVertices (C i).walk) (walkVertices (C j).walk) := by
  suffices dir : ∀ i j, i < j → Disjoint (walkVertices (C i).walk) (walkVertices (C j).walk) by
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact dir i j lt
    · exact (dir j i lt).symm
  intro i j lt
  refine disjoint_left.2 fun v hi hj => ?_
  exact ((C i).registered_point hi).2
    (nested i j lt ((C j).closed.isClosed.frontier_subset ((C j).registered_point hj)))

/-- Trim the extensions of the actual combed rails on the outside of the
last intermediate guard. Every resulting walk crosses all the
intermediate guard circuits and avoids the protected side. -/
theorem receiver_trim_access_to_guards {p q r : ℕ} {A : RailedAnnulus G p q}
    {guard : Set SphereSpace} (access : ReceiverAnnulusAccess Γ A guard)
    (host : L ≤ Graph.ofSimpleGraph G) (C : Fin (r + 1) → ReceiverGuardCycle Γ G)
    (nested : ∀ i j, i < j → (C j).disc ⊆ interior (C i).disc)
    (inside : ∀ i, (C i).disc ⊆ interior access.disc)
    (guardInside : guard ⊆ interior (C (Fin.last r)).disc)
    {ports : Set V} (rail : ports ↪ Fin q)
    (onRim : ports ⊆ (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph.verts)
    (P : ∀ x : ports, G.Walk x.val (access.anchor (rail x)).val)
    (path : ∀ x, (P x).IsPath)
    (le : ∀ x, receiverLabelSubgraph (P x).toSubgraph ≤ L)
    (inDisc : ∀ x, graphDrawingSubgraphU Γ (receiverLabelSubgraph (P x).toSubgraph) ⊆ access.disc)
    (apart : Pairwise fun u v => Disjoint (walkVertices (P u)) (walkVertices (P v))) :
    ∃ (last : ports → L.vertexSet) (Q : ∀ x : ports, G.Walk x.val (last x).val),
      (∀ x, (Q x).IsPath ∧ (Q x).toSubgraph ≤ (P x).toSubgraph ∧
        receiverLabelSubgraph (Q x).toSubgraph ≤ L ∧
        graphDrawingSubgraphU Γ (receiverLabelSubgraph (Q x).toSubgraph) ⊆
          access.disc \ interior (C (Fin.last r)).disc) ∧
      (Pairwise fun u v => Disjoint (walkVertices (Q u)) (walkVertices (Q v))) ∧
      (∀ x i, (walkVertices (Q x) ∩ walkVertices (C i).walk).Nonempty) := by
  let endGuard := C (Fin.last r)
  let D := (interior endGuard.disc)ᶜ
  obtain ⟨disc, boundary⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere endGuard.closed
  let atPort (x : ports) : L.vertexSet := ⟨x.val, access.centreLe.vertexSet_mono (onRim x.property)⟩
  have portBd (x : ports) : (Γ.iso.vertexEquiv (atPort x)).val ∈ frontier access.disc :=
    access.centreTrace.symm ▸ graphDrawingVertexSet_subset_subgraphU_of_mem Γ (onRim x.property)
      ⟨(atPort x).property, rfl⟩
  have aStart (x : ports) : (Γ.iso.vertexEquiv (atPort x)).val ∈ interior D := by
    rw [interior_receiver_complement sphereSpace_isClosedSurface sphereSpace_isSphere endGuard.closed]
    exact fun h => (portBd x).2 (inside _ h)
  have aFinish (x : ports) : (Γ.iso.vertexEquiv (access.anchor (rail x))).val ∉ D :=
    not_not_intro (guardInside (access.anchorPoint (rail x)))
  have front : frontier D = graphDrawingSubgraphU Γ (receiverLabelSubgraph endGuard.walk.toSubgraph) := by
    rw [GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface disc, boundary,
      ← GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface endGuard.closed, endGuard.frontier_eq]
  choose finish Q simple sub retained region finishAt using fun x =>
    receiver_trim_registered_host_path Γ host endGuard.le disc.isClosed front (atPort x) (access.anchor (rail x))
      (P x) (path x) (le x) (aStart x) (aFinish x)
  have finishFront (x : ports) : (Γ.iso.vertexEquiv (finish x)).val ∈ frontier endGuard.disc := by
    have onExt : (Γ.iso.vertexEquiv (finish x)).val ∈ frontier D := by
      have h : (Γ.iso.vertexEquiv (finish x)).val ∈
          graphDrawingSubgraphU Γ (receiverLabelSubgraph (Q x).toSubgraph) ∩ frontier D :=
        (finishAt x).symm ▸ mem_singleton _
      exact h.2
    rw [GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface disc, boundary,
      ← GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface endGuard.closed] at onExt
    exact onExt
  have subtrace (x : ports) : graphDrawingSubgraphU Γ (receiverLabelSubgraph (Q x).toSubgraph) ⊆
      graphDrawingSubgraphU Γ (receiverLabelSubgraph (P x).toSubgraph) := by
    intro z hz
    rcases hz with hv | he
    · obtain ⟨v, hv, hz⟩ := mem_iUnion₂.1 hv
      exact Or.inl (mem_iUnion₂.2 ⟨v, (sub x).1 hv, hz⟩)
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 he
      have h : e ∈ (P x).toSubgraph.edgeSet := by
        rw [receiverLabelSubgraph_edgeSet] at he
        induction e using Sym2.inductionOn with
        | _ a b => exact (P x).toSubgraph.mem_edgeSet.2 ((sub x).2 ((Q x).toSubgraph.mem_edgeSet.1 he))
      exact Or.inr (mem_iUnion₂.2 ⟨e, receiverLabelSubgraph_edgeSet _ |>.symm ▸ h, hz⟩)
  refine ⟨finish, Q, fun x => ⟨simple x, sub x, retained x, fun p hp => ⟨inDisc x (subtrace x hp), region x hp⟩⟩,
    ?_, ?_⟩
  · intro x y ne
    exact (apart ne).mono (fun _ hv => (P x).mem_verts_toSubgraph.1
      ((sub x).1 ((Q x).mem_verts_toSubgraph.2 hv))) (fun _ hv => (P y).mem_verts_toSubgraph.1
      ((sub y).1 ((Q y).mem_verts_toSubgraph.2 hv)))
  · intro x i
    rcases (Fin.le_last i).lt_or_eq with lt | rfl
    · have fromInside : (Γ.iso.vertexEquiv (finish x)).val ∈ interior (C i).disc :=
        nested i (Fin.last r) lt (endGuard.closed.isClosed.frontier_subset (finishFront x))
      have toOutside : (Γ.iso.vertexEquiv (atPort x)).val ∉ (C i).disc :=
        fun h => (portBd x).2 (inside i h)
      obtain ⟨v, hv, hr⟩ := receiver_registered_host_path_hits_guard Γ host (C i).le (C i).closed
        (C i).frontier_eq (finish x) (atPort x) (Q x).reverse (simple x).reverse
        (Walk.toSubgraph_reverse (Q x) |>.symm ▸ retained x) fromInside toOutside
      exact ⟨v, by simpa only [walkVertices, Walk.support_reverse, List.mem_reverse] using hv,
        (C i).walk.mem_verts_toSubgraph.1 hr⟩
    · have hv := (vertex_on_registered_rim Γ endGuard.le).1 (endGuard.frontier_eq ▸ finishFront x)
      exact ⟨(finish x).val, (Q x).end_mem_support, endGuard.walk.mem_verts_toSubgraph.1 hv⟩

private theorem receiver_walk_trace_vertex {a b : V} (P : G.Walk a b)
    (register : receiverLabelSubgraph P.toSubgraph ≤ L) {v : V} (hv : v ∈ P.support) :
    let h := register.vertexSet_mono (P.mem_verts_toSubgraph.2 hv)
    (Γ.iso.vertexEquiv ⟨v, h⟩).val ∈ graphDrawingSubgraphU Γ (receiverLabelSubgraph P.toSubgraph) := by
  intro h
  exact graphDrawingVertexSet_subset_subgraphU_of_mem Γ (P.mem_verts_toSubgraph.2 hv) ⟨h, rfl⟩

set_option maxHeartbeats 1500000 in
/-- Assemble the bank of the actual receiver. The intermediate cycles,
trimmed combed rails and planted stems form a rural annular drawing on
the host's labels. Links in that drawing continue to their own leaves. -/
theorem receiver_gateway_bank [Finite V] {p q r n : ℕ} {A : RailedAnnulus G p q}
    {guard : Set SphereSpace} (access : ReceiverAnnulusAccess Γ A guard)
    (host : L ≤ Graph.ofSimpleGraph G) (guardDisc : IsClosedDisc guard)
    (C : Fin (r + 1) → ReceiverGuardCycle Γ G)
    (nested : ∀ i j, i < j → (C j).disc ⊆ interior (C i).disc)
    (inside : ∀ i, (C i).disc ⊆ interior access.disc)
    (guardInside : guard ⊆ interior (C (Fin.last r)).disc)
    {ports exterior forbidden : Set V} (active : ports.ncard ≤ r + 1) (capacity : r * r < n)
    (rail : ports ↪ Fin q)
    (onRim : ports ⊆ (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).toSubgraph.verts)
    (off : Disjoint exterior (A.interiorPart.verts ∪ {u ∈ A.compass.verts |
      A.drawing.pt u ∈ inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)}))
    (inward : ∀ x : ports, ∃ y ∈ A.interiorPart.verts ∪ {u ∈ A.compass.verts |
      A.drawing.pt u ∈ inner (A.drawing.cycleImage
        (A.ring ⟨p / 2, by have := A.rings_ge; omega⟩).support.dropLast)},
      (A.rail (rail x)).toSubgraph.Adj x.val y)
    (top : Fin n → V) (foot leaf : Fin n ↪ V)
    (stem : ∀ i, G.Walk (top i) (foot i)) (tail : ∀ i, G.Walk (foot i) (leaf i))
    (simple : ∀ i, ((stem i).append (tail i)).IsPath)
    (apart : Pairwise fun i j => Disjoint (walkVertices ((stem i).append (tail i)))
      (walkVertices ((stem j).append (tail j))))
    (sLe : ∀ i, receiverLabelSubgraph (stem i).toSubgraph ≤ L)
    (tLe : ∀ i, receiverLabelSubgraph (tail i).toSubgraph ≤ L)
    (stemRegion : ∀ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (stem i).toSubgraph) ⊆
      interior access.disc \ interior guard)
    (stemRim : ∀ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (stem i).toSubgraph) ∩ frontier guard =
      { (Γ.iso.vertexEquiv ⟨foot i, (sLe i).vertexSet_mono (stem i).end_mem_verts_toSubgraph⟩).val })
    (tailRegion : ∀ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (tail i).toSubgraph) ⊆
      interior (C (Fin.last r)).disc)
    (meets : ∀ i j, (walkVertices (C i).walk ∩ walkVertices (stem j)).Nonempty)
    (forbiddenInside : ∀ v : L.vertexSet, v.val ∈ forbidden → (Γ.iso.vertexEquiv v).val ∈ interior guard)
    (tailAvoids : ∀ i, Disjoint (walkVertices (tail i)) forbidden) :
    ∃ (N : Neighborhood V (Sym2 V)) (_P : Presentation N), N.Ω.bar = ports ∧ N.IsRural ∧
      (∀ i, foot i ∈ N.Ω₀.bar) ∧
      ∃ (ν : V → SphereSpace) (φ : Circle ≃ₜ discBd access.disc),
        (∀ v : L.vertexSet, ν v.val = (Γ.iso.vertexEquiv v).val) ∧
        AgreesWithOArcHomeo ν N.Ω (discBd access.disc) φ ∧ InjOn ν N.Ω.bar ∧
      ∃ (slot : ports ↪ Fin n) (W : ∀ x : ports, G.Walk x.val (leaf (slot x))),
        (∀ x, (W x).IsPath ∧ walkVertices (W x) ∩ exterior ⊆ {x.val} ∧
          Disjoint (walkVertices (W x)) forbidden) ∧
        (Pairwise fun x y => Disjoint (walkVertices (W x)) (walkVertices (W y))) ∧
        ∃ (select : Fin (r + 1) ↪ Fin n) (chosen : ports ↪ Fin (r + 1)),
          slot = chosen.trans select ∧ StrictMono select ∧
          ((∀ ⦃i j l⦄, i < j → j < l →
            N.Ω₀.IsClockwise3 (foot (select i)) (foot (select j)) (foot (select l))) ∨
          (∀ ⦃i j l⦄, i < j → j < l →
            N.Ω₀.IsClockwise3 (foot (select l)) (foot (select j)) (foot (select i)))) ∧
          ∃ R : ports → Graph V (Sym2 V),
            (∀ x, IsGraphPathWithEnds N.G (R x) x.val (foot (slot x)) ∧ foot (slot x) ∈ N.Ω₀.bar) ∧
            Pairwise fun x y => Disjoint (R x).vertexSet (R y).vertexSet := by
  classical
  let : Nonempty SphereSpace := ⟨(guardDisc.isOArc_discBd.some 1).val⟩
  obtain ⟨raw, rawH, rawApart⟩ := access.port_tails rail onRim off inward
  obtain ⟨stop, trimmed, trimmedH, trimApart, trimMeets⟩ :=
    receiver_trim_access_to_guards access host C nested inside guardInside rail onRim raw
      (fun x => (rawH x).1) (fun x => (rawH x).2.1) (fun x => (rawH x).2.2.1) rawApart
  let I := ports ⊕ (Fin n ⊕ Fin (r + 1))
  let a : I → V
    | .inl x => x.val
    | .inr (.inl i) => top i
    | .inr (.inr j) => (C j).base
  let b : I → V
    | .inl x => (stop x).val
    | .inr (.inl i) => foot i
    | .inr (.inr j) => (C j).base
  let U : ∀ i, G.Walk (a i) (b i)
    | .inl x => trimmed x
    | .inr (.inl i) => stem i
    | .inr (.inr j) => (C j).walk
  let H := ⨆ i, (U i).toSubgraph
  let K := receiverLabelSubgraph H
  have register (i : I) : receiverLabelSubgraph (U i).toSubgraph ≤ L := by
    rcases i with x | (i | j)
    · exact (trimmedH x).2.2.1
    · exact sLe i
    · exact (C j).le
  obtain ⟨below, traceUnion⟩ := receiver_draw_walk_union Γ host a b U register
  change K ≤ L at below
  change graphDrawingSubgraphU Γ K = ⋃ i, graphDrawingSubgraphU Γ (receiverLabelSubgraph (U i).toSubgraph) at traceUnion
  have cOutside (j : Fin (r + 1)) : Disjoint (frontier (C j).disc) (interior (C (Fin.last r)).disc) := by
    rcases (Fin.le_last j).lt_or_eq with lt | rfl
    · exact disjoint_left.2 (fun v hv hs => hv.2 (nested j _ lt (interior_subset hs)))
    · exact disjoint_left.2 (fun _ hv hs => hv.2 hs)
  have cutInside : guard ⊆ interior access.disc :=
    (guardInside.trans interior_subset).trans (inside (Fin.last r))
  obtain ⟨ΩΓ, traceΩ, _, _, posΩ, _, _, _⟩ := GM09.GraphDrawing.ofSubgraph Γ below
  have sphereTrace : ΩΓ.drawing.U ⊆ access.disc \ discInt guard := by
    rw [traceΩ, traceUnion]
    intro v hv
    obtain ⟨i, hv⟩ := mem_iUnion.1 hv
    have placed : v ∈ access.disc \ interior guard := by
      rcases i with x | (i | j)
      · exact ⟨((trimmedH x).2.2.2 hv).1,
          fun h => ((trimmedH x).2.2.2 hv).2 (guardInside (interior_subset h))⟩
      · exact ⟨interior_subset ((stemRegion i) hv).1, ((stemRegion i) hv).2⟩
      · have onFront : v ∈ frontier (C j).disc := (C j).frontier_eq.symm ▸ hv
        exact ⟨interior_subset (inside j ((C j).closed.isClosed.frontier_subset onFront)),
          fun h => disjoint_left.1 (cOutside j) onFront (guardInside (interior_subset h))⟩
    refine ⟨placed.1, ?_⟩
    intro h
    exact placed.2 (by
      by_contra hn
      exact h.2 ((GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface guardDisc) ▸
        (show v ∈ frontier guard from ⟨subset_closure h.1, hn⟩)))
  obtain ⟨Ω, Ω₀, h, h₀, P, f, g, bar, bar₀, cont, _, backCont, back, exactOuter, _, registerPlane, chart, _⟩ :=
    receiver_annular_presentation ΩΓ access.closedDisc guardDisc (cutInside.trans interior_subset) sphereTrace
  let N : Neighborhood V (Sym2 V) := ⟨K, Ω, Ω₀, ΩΓ.finite_V, ΩΓ.finite_E, h, h₀⟩
  have rural : N.IsRural := ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
    P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩
  have includeWalk (i : I) : (U i).toSubgraph ≤ H := le_iSup (fun i => (U i).toSubgraph) i
  have vPort (x : ports) : x.val ∈ H.verts := (includeWalk (.inl x)).1 (trimmed x).start_mem_verts_toSubgraph
  have vFoot (i : Fin n) : foot i ∈ H.verts := (includeWalk (.inr (.inl i))).1 (stem i).end_mem_verts_toSubgraph
  have portFront (x : ports) :
      (Γ.iso.vertexEquiv ⟨x.val, below.vertexSet_mono (vPort x)⟩).val ∈ frontier access.disc :=
    access.centreTrace.symm ▸ graphDrawingVertexSet_subset_subgraphU_of_mem Γ (onRim x.property) ⟨_, rfl⟩
  have footFront (i : Fin n) :
      (Γ.iso.vertexEquiv ⟨foot i, below.vertexSet_mono (vFoot i)⟩).val ∈ frontier guard := by
    have on : (Γ.iso.vertexEquiv ⟨foot i, below.vertexSet_mono (vFoot i)⟩).val ∈
        graphDrawingSubgraphU Γ (receiverLabelSubgraph (stem i).toSubgraph) ∩ frontier guard :=
      (stemRim i).symm ▸ mem_singleton _
    exact on.2
  have point (v : H.verts) :
      (ΩΓ.iso.vertexEquiv ⟨v.val, v.property⟩).val =
        (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.property⟩).val := posΩ ⟨v.val, v.property⟩
  have footRim (i : Fin n) : foot i ∈ N.Ω₀.bar := bar₀.symm ▸ ⟨vFoot i, by
    rw [point ⟨foot i, vFoot i⟩, ← GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface guardDisc]
    exact footFront i⟩
  have regionAt (v : H.verts) :
      ∃ i, (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.property⟩).val ∈
        graphDrawingSubgraphU Γ (receiverLabelSubgraph (U i).toSubgraph) := by
    have hv := graphDrawingVertexSet_subset_subgraphU_of_mem Γ
      (show v.val ∈ K.vertexSet from v.property) ⟨below.vertexSet_mono v.property, rfl⟩
    rwa [traceUnion, mem_iUnion] at hv
  have touchesOld (v : H.verts)
      (loc : (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.property⟩).val ∈ frontier access.disc) :
      v.val ∈ ports := by
    obtain ⟨i, hi⟩ := regionAt v
    rcases i with x | (i | j)
    · have hsub : graphDrawingSubgraphU Γ (receiverLabelSubgraph (trimmed x).toSubgraph) ⊆
          graphDrawingSubgraphU Γ (receiverLabelSubgraph (raw x).toSubgraph) := by
        have sub : receiverLabelSubgraph (trimmed x).toSubgraph ≤ receiverLabelSubgraph (raw x).toSubgraph := by
          apply (Compatible.of_le_le (receiverLabelSubgraph_le _) (receiverLabelSubgraph_le _)).le_iff.2
          refine ⟨(trimmedH x).2.1.1, ?_⟩
          rw [receiverLabelSubgraph_edgeSet, receiverLabelSubgraph_edgeSet]
          exact Subgraph.edgeSet_mono (trimmedH x).2.1
        intro p hp
        rcases hp with hv | he
        · obtain ⟨v, hv, hp⟩ := mem_iUnion₂.1 hv
          exact Or.inl (mem_iUnion₂.2 ⟨v, sub.vertexSet_mono hv, hp⟩)
        · obtain ⟨e, he, hp⟩ := mem_iUnion₂.1 he
          exact Or.inr (mem_iUnion₂.2 ⟨e, sub.edgeSet_mono he, hp⟩)
      have hloc : (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.property⟩).val =
          (Γ.iso.vertexEquiv ⟨x.val, access.centreLe.vertexSet_mono (onRim x.property)⟩).val :=
        mem_singleton_iff.1 ((rawH x).2.2.2.1 ▸ (show
          (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.property⟩).val ∈
            graphDrawingSubgraphU Γ (receiverLabelSubgraph (raw x).toSubgraph) ∩ frontier access.disc from
          ⟨hsub hi, loc⟩))
      exact (congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext hloc))).symm ▸ x.property
    · exact False.elim (loc.2 ((stemRegion i) hi).1)
    · exact False.elim (loc.2 (inside j ((C j).closed.isClosed.frontier_subset ((C j).frontier_eq.symm ▸ hi))))
  have outerBar : N.Ω.bar = ports := by
    rw [show N.Ω = Ω from rfl, bar]
    refine subset_antisymm (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨hvK, hvB⟩ := hv
      rw [point ⟨v, hvK⟩, ← GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface access.closedDisc] at hvB
      exact touchesOld ⟨v, hvK⟩ hvB
    · let x : ports := ⟨v, hv⟩
      refine ⟨vPort x, ?_⟩
      rw [point ⟨v, vPort x⟩, ← GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface access.closedDisc]
      exact portFront x
  let ν (v : V) : SphereSpace := if hv : v ∈ L.vertexSet then (Γ.iso.vertexEquiv ⟨v, hv⟩).val
    else (guardDisc.isOArc_discBd.some 1).val
  have νAt (v : L.vertexSet) : ν v.val = (Γ.iso.vertexEquiv v).val := by
    simp only [ν, dite_eq_left v.property]
  have outline : subBd P.Δ = f '' discBd access.disc :=
    exactOuter.symm ▸ (chart access.disc Subset.rfl access.closedDisc).2
  obtain ⟨φ, sourceOrder⟩ := receiver_pull_back_outer_order P cont backCont back outline ν (by
    intro v hv
    let x : ports := ⟨v, outerBar ▸ hv⟩
    refine ⟨?_, ?_⟩
    · rw [νAt ⟨v, below.vertexSet_mono (vPort x)⟩]
      exact access.closedDisc.isClosed.frontier_subset (portFront x)
    · rw [registerPlane, point ⟨v, vPort x⟩, νAt ⟨v, below.vertexSet_mono (vPort x)⟩])
  have νInj : InjOn ν N.Ω.bar := by
    intro u hu v hv eq
    have huL := below.vertexSet_mono (vPort ⟨u, outerBar ▸ hu⟩)
    have hvL := below.vertexSet_mono (vPort ⟨v, outerBar ▸ hv⟩)
    rw [νAt ⟨u, huL⟩, νAt ⟨v, hvL⟩] at eq
    exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext eq))
  let E : ports ≃ Fin ports.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq ports)
  let inc (i : I) : (U i).toSubgraph.spanningCoe ≤ H.spanningCoe := Subgraph.spanningCoe_le_of_le (includeWalk i)
  let W (i : I) : H.spanningCoe.Walk (a i) (b i) :=
    (U i).transfer H.spanningCoe (by
      intro e he
      induction e using Sym2.inductionOn with
      | _ v w => exact H.spanningCoe.mem_edgeSet.2 (inc i (Walk.adj_toSubgraph_iff_mem_edges.2 he)))
  have wSupport (i : I) : walkVertices (W i) = walkVertices (U i) :=
    congrArg (fun support : List V => {v | v ∈ support}) (Walk.support_transfer ..)
  let X (i : Fin ports.ncard) := W (.inl (E.symm i))
  let Y (i : Fin n) := (W (.inr (.inl i))).reverse
  let Z (j : Fin (r + 1)) := W (.inr (.inr j))
  have xV (i : Fin ports.ncard) : walkVertices (X i) = walkVertices (trimmed (E.symm i)) := wSupport (.inl (E.symm i))
  have yV (i : Fin n) : walkVertices (Y i) = walkVertices (stem i) := by
    ext v
    change v ∈ ((W (.inr (.inl i))).reverse).support ↔ v ∈ (stem i).support
    rw [Walk.support_reverse, List.mem_reverse]
    exact Set.ext_iff.1 (wSupport (.inr (.inl i))) v
  have zV (j : Fin (r + 1)) : walkVertices (Z j) = walkVertices (C j).walk := wSupport (.inr (.inr j))
  have membership {v : V} {i : Fin n} (h : v ∈ (stem i).support ∨ v ∈ (tail i).support) :
      v ∈ ((stem i).append (tail i)).support := ((stem i).mem_support_append_iff (tail i)).2 h
  obtain ⟨select, incOrder, order, routing, hits, route, routeH, routeApart⟩ :=
    receiver_choose_ordered_guard_links (N := N) (H := H) rfl capacity active E.symm.toEmbedding
      foot footRim (fun v hv => vPort ⟨v, hv⟩)
      (fun i => (stop (E.symm i)).val) top (fun j => (C j).base) X Y Z
      (fun i j ne => by
        change Disjoint (walkVertices (X i)) (walkVertices (X j))
        rw [xV i, xV j]
        exact trimApart (E.symm.injective.ne ne))
      (fun i j ne => by
        change Disjoint (walkVertices (Y i)) (walkVertices (Y j))
        rw [yV i, yV j]
        exact (apart ne).mono (fun _ h => membership (Or.inl h)) (fun _ h => membership (Or.inl h)))
      (fun i j ne => by
        change Disjoint (walkVertices (Z i)) (walkVertices (Z j))
        rw [zV i, zV j]
        exact receiver_guard_paths_disjoint C nested ne)
      (fun i j => by rw [xV, zV]; exact trimMeets (E.symm i) j)
      (fun i j => by rw [zV, yV]; exact meets i j)
  have privateTail (i : Fin n) : walkVertices (tail i) ∩ H.verts ⊆ {foot i} := by
    intro v hv
    have pointI := tailRegion i (receiver_walk_trace_vertex (tail i) (tLe i) hv.1)
    have hV := hv.2
    change v ∈ (⨆ i, (U i).toSubgraph).verts at hV
    rw [Subgraph.verts_iSup] at hV
    obtain ⟨j, hj⟩ := mem_iUnion.1 hV
    have hj' := receiver_walk_trace_vertex (Γ := Γ) (U j) (register j) ((U j).mem_verts_toSubgraph.1 hj)
    rcases j with x | (j | j)
    · exact (((trimmedH x).2.2.2 hj').2 pointI).elim
    · by_cases eq : i = j
      · subst j
        by_contra different
        have hTail : v ∈ (tail i).support.tail :=
          ((tail i).mem_support_iff.1 hv.1).resolve_left different
        exact ((Walk.isPath_append (stem i) (tail i)).1 (simple i)).2.2
          ((stem i).mem_verts_toSubgraph.1 hj) hTail
      · exact (Set.disjoint_left.1 (apart eq) (membership (Or.inr hv.1))
          (membership (Or.inl ((stem j).mem_verts_toSubgraph.1 hj)))).elim
    · exact (disjoint_left.1 (cOutside j) ((C j).frontier_eq.symm ▸ hj') pointI).elim
  obtain ⟨chosen, links, endpoint, walkH, disjointW⟩ :=
    receiver_extend_gateway_linkage (select.trans foot) (select.trans leaf) routing
      (fun i => tail (select i)) (fun i => (simple (select i)).of_append_right)
      (fun i j ne => (apart (select.injective.ne ne)).mono
        (fun _ h => membership (Or.inr h)) (fun _ h => membership (Or.inr h)))
      (fun i => privateTail (select i)) (fun x => by
        obtain ⟨i, hi⟩ := routing.finish_mem x
        exact hi ▸ vFoot (select i))
  let slot := chosen.trans select
  have rootPoint (x : ports) : routing.finish x = foot (slot x) := (endpoint x).symm
  have hTOut (i : Fin n) : Disjoint (walkVertices (tail i)) exterior := by
    refine disjoint_left.2 fun v hv he => ?_
    have hL : v ∈ L.vertexSet := (tLe i).vertexSet_mono ((tail i).mem_verts_toSubgraph.2 hv)
    have p := tailRegion i (receiver_walk_trace_vertex (tail i) (tLe i) hv)
    exact disjoint_left.1 off he (access.inside ⟨v, hL⟩ (inside _ (interior_subset p)))
  have routeV (x : ports) (v : walkVertices (routing.walk x)) : v.val ∈ H.verts :=
    (routeH x).1.1.vertexSet_mono ((routeH x).2.symm ▸ v.property)
  have nowhere (v : H.verts) : v.val ∉ forbidden := by
    intro bad
    have pos := forbiddenInside ⟨v.val, below.vertexSet_mono v.property⟩ bad
    have belongs : (ΩΓ.iso.vertexEquiv ⟨v.val, v.property⟩).val ∈ ΩΓ.drawing.U :=
      ΩΓ.drawing.V_subset_U (ΩΓ.iso.vertexEquiv ⟨v.val, v.property⟩).property
    have away := (sphereTrace belongs).2
    rw [point v] at away
    exact away ⟨interior_subset pos, fun h =>
      ((GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface guardDisc).symm ▸ h :
        (Γ.iso.vertexEquiv ⟨v.val, below.vertexSet_mono v.property⟩).val ∈ frontier guard).2 pos⟩
  have exteriorPorts (v : H.verts) (hv : v.val ∈ exterior) : v.val ∈ ports := by
    have belongs : (ΩΓ.iso.vertexEquiv ⟨v.val, v.property⟩).val ∈ ΩΓ.drawing.U :=
      ΩΓ.drawing.V_subset_U (ΩΓ.iso.vertexEquiv ⟨v.val, v.property⟩).property
    have inDisc := (sphereTrace belongs).1
    rw [point v] at inDisc
    exact touchesOld v ⟨subset_closure inDisc, fun hi => disjoint_left.1 off hv
      (access.inside ⟨v.val, below.vertexSet_mono v.property⟩ hi)⟩
  refine ⟨N, P, outerBar, rural, footRim, ν, φ, νAt, sourceOrder, νInj, slot, links, ?_, disjointW, select, chosen, rfl, incOrder, order, route, ?_, routeApart⟩
  · intro x
    refine ⟨(walkH x).1, ?_, disjoint_left.2 ?_⟩
    · rintro v ⟨hv, he⟩
      rcases (walkH x).2 hv with h | h
      · exact (hits x).1 ▸ (show v ∈ walkVertices (routing.walk x) ∩ ports from
          ⟨h, exteriorPorts ⟨v, routeV x ⟨v, h⟩⟩ he⟩)
      · exact (disjoint_left.1 (hTOut (slot x)) h he).elim
    · intro v hv bad
      rcases (walkH x).2 hv with h | h
      · exact nowhere ⟨v, routeV x ⟨v, h⟩⟩ bad
      · exact disjoint_left.1 (tailAvoids (slot x)) h bad
  · intro x
    exact ⟨rootPoint x ▸ (routeH x).1, footRim (slot x)⟩

/-- Four prescribed catalogue slots alternate exactly as indicated by the
top line of the literal receiver rectangle. -/
theorem WallRectangle.receiver_slot_crossing {m n : ℕ} (wall : WallRectangle m)
    (column : Fin n ↪ ℕ) (mono : StrictMono column)
    (left : ∀ i, wall.left + 1 < column i) (right : ∀ i, column i < wall.right)
    {a b c d : Fin n} (ab : a < b) (bc : b < c) (outside : d < a ∨ c < d) :
    PairsCrossOn (discBd wall.receiverBox) (wall.receiverSlotPoints column a)
      (wall.receiverSlotPoints column c) (wall.receiverSlotPoints column b)
      (wall.receiverSlotPoints column d) := by
  let p := wall.receiverSlotPoints column
  let h : ℝ := (wall.top.val : ℝ) - 1 / 2
  let x (i : Fin n) : ℝ := column i
  have pos (i : Fin n) : p i = receiverComplexCoordinates (x i, h) := rfl
  have order : StrictMono x := by
    intro i j lt
    change (column i : ℝ) < (column j : ℝ)
    exact_mod_cast (mono lt)
  have width : (wall.left : ℝ) + 8 < (wall.right : ℝ) := by exact_mod_cast wall.width
  have disc : IsClosedDisc wall.receiverBox ∧ discBd wall.receiverBox = frontier wall.receiverBox :=
    isClosedDisc_rect (by linarith) (by linarith)
  have bounds (i : Fin n) : x i ∈ Icc ((wall.left : ℝ) + 3 / 2) ((wall.right : ℝ) - 1 / 2) := by
    have ha : (wall.left : ℝ) + 2 ≤ (column i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (left i))
    have hb : (column i : ℝ) + 1 ≤ (wall.right : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (right i))
    change ((wall.left : ℝ) + 3 / 2 ≤ (column i : ℝ)) ∧ ((column i : ℝ) ≤ (wall.right : ℝ) - 1 / 2)
    constructor <;> linarith
  have top (z : ℂ) (hz : z.re ∈ Icc ((wall.left : ℝ) + 3 / 2) ((wall.right : ℝ) - 1 / 2))
      (he : z.im = h) : z ∈ discBd wall.receiverBox := by
    rw [disc.2]
    exact top_subset_frontier_rect hz he (by linarith)
  let line := receiverComplexCoordinates '' (Icc (x a) (x c) ×ˢ {h})
  have shape : IsLineWithEnds line (p a) (p c) := by
    rw [pos a, pos c]
    exact isLineWithEnds_image_embedding receiverComplexCoordinates.isEmbedding
      (horizontal_interval_isLine (order (ab.trans bc)) h)
  have sub : line ⊆ discBd wall.receiverBox := by
    rintro z ⟨w, hw, rfl⟩
    exact top _ ⟨(bounds a).1.trans hw.1.1, hw.1.2.trans (bounds c).2⟩ hw.2
  have hit : p b ∈ line \ {p a, p c} := by
    refine ⟨⟨(x b,h), ⟨⟨(order ab).le, (order bc).le⟩, rfl⟩, (pos b).symm⟩, ?_⟩
    exact fun e => e.elim (fun h => ab.ne' (p.injective h)) (fun h => bc.ne (p.injective h))
  have miss : p d ∉ line := by
    rintro ⟨w, hw, e⟩
    have eq : w.1 = x d := congrArg Prod.fst (receiverComplexCoordinates.injective (e.trans (pos d)))
    rcases outside with lt | lt
    · exact (order lt).not_ge (eq ▸ hw.1.1)
    · exact (order lt).not_ge (eq ▸ hw.1.2)
  apply receiver_cross_along_boundary_line disc.1.isOArc_discBd shape sub hit _ miss
  rw [pos d]
  exact top _ (bounds d) rfl

private theorem receiver_clockwise_index_between {th : ℕ} (Ω : CyclicPerm V) (e : Fin th ↪ V)
    (on : ∀ i, e i ∈ Ω.bar)
    (sorted : ∀ ⦃i j l⦄, i < j → j < l → Ω.IsClockwise3 (e i) (e j) (e l))
    {a b c : Fin th} (ac : a < c) (clockwise : Ω.IsClockwise3 (e a) (e b) (e c)) :
    a < b ∧ b < c := by
  obtain ⟨ab, _, bc, _, _, _, _, _, _⟩ := Ω.isClockwise3_iff.1 clockwise
  have ab' : a ≠ b := fun eq => ab (congrArg e eq)
  have bc' : b ≠ c := fun eq => bc (congrArg e eq)
  have notSwap : ¬ Ω.IsClockwise3 (e a) (e c) (e b) := by
    rcases Ω.isClockwise3_trichotomy (on a) (on b) (on c) ab (e.injective.ne ac.ne) bc with h | h
    · exact h.2
    · exact False.elim (h.2 clockwise)
  exact ⟨(lt_or_gt_of_ne ab').resolve_right (fun h => notSwap (Ω.isClockwise3_rotate (sorted h ac))),
    (lt_or_gt_of_ne bc').resolve_right (fun h => notSwap (sorted ac h))⟩

/-- The ordered candidate feet in a rural bank determine the same
four-point alternation as their prescribed catalogue slots. -/
theorem receiver_paired_slot_alternation {m n q : ℕ} (wall : WallRectangle m)
    (column : Fin n ↪ ℕ) (mono : StrictMono column)
    (left : ∀ i, wall.left + 1 < column i) (right : ∀ i, column i < wall.right)
    (Ω : CyclicPerm V) (foot : Fin n ↪ V) (select : Fin q ↪ Fin n) (inc : StrictMono select)
    (on : ∀ i, foot (select i) ∈ Ω.bar)
    (ordered : (∀ ⦃i j l⦄, i < j → j < l → Ω.IsClockwise3 (foot (select i)) (foot (select j)) (foot (select l))) ∨
      (∀ ⦃i j l⦄, i < j → j < l → Ω.IsClockwise3 (foot (select l)) (foot (select j)) (foot (select i))))
    {a b c d : Fin q} (cross : Ω.Crosses (foot (select a)) (foot (select c)) (foot (select b)) (foot (select d))) :
    PairsCrossOn (discBd wall.receiverBox) (wall.receiverSlotPoints column (select a))
      (wall.receiverSlotPoints column (select c)) (wall.receiverSlotPoints column (select b))
      (wall.receiverSlotPoints column (select d)) := by
  let e := select.trans foot
  have claim (Ω' : CyclicPerm V) (on' : ∀ i, e i ∈ Ω'.bar)
      (order' : ∀ ⦃i j l⦄, i < j → j < l → Ω'.IsClockwise3 (e i) (e j) (e l))
      ⦃a b c d : Fin q⦄ (ac : a < c) (cross' : Ω'.Crosses (e a) (e c) (e b) (e d)) :
      PairsCrossOn (discBd wall.receiverBox) (wall.receiverSlotPoints column (select a))
        (wall.receiverSlotPoints column (select c)) (wall.receiverSlotPoints column (select b))
        (wall.receiverSlotPoints column (select d)) := by
    have direct {b d : Fin q} (hin : e b ∈ Ω'.interval (e a) (e c)) (hout : e d ∈ Ω'.interval (e c) (e a)) :
        PairsCrossOn (discBd wall.receiverBox) (wall.receiverSlotPoints column (select a))
          (wall.receiverSlotPoints column (select c)) (wall.receiverSlotPoints column (select b))
          (wall.receiverSlotPoints column (select d)) := by
      obtain ⟨ab, bc⟩ := receiver_clockwise_index_between Ω' e on' order' ac hin.2
      have notBetween : ¬ (a < d ∧ d < c) := by
        rintro ⟨ad, dc⟩
        exact disjoint_left.1 (Ω'.disjoint_interval_swap (e a) (e c))
          (by
            have cw := order' ad dc
            exact ⟨⟨on' d, fun h => h.elim (e.injective.ne ad.ne') (e.injective.ne dc.ne)⟩, cw⟩) hout
      have na : d ≠ a := fun h => hout.1.2 (Or.inr (congrArg e h))
      have nc : d ≠ c := fun h => hout.1.2 (Or.inl (congrArg e h))
      rcases lt_or_gt_of_ne na with da | ad
      · exact wall.receiver_slot_crossing column mono left right (inc ab) (inc bc) (Or.inl (inc da))
      · have cd := (lt_or_gt_of_ne nc).resolve_left (fun dc => notBetween ⟨ad, dc⟩)
        exact wall.receiver_slot_crossing column mono left right (inc ab) (inc bc) (Or.inr (inc cd))
    rcases (Ω'.crosses_iff_interval.1 cross') with ⟨hin, hout⟩ | ⟨hin, hout⟩
    · exact direct hin hout
    · exact GM06.CrossesOn.symm_right (direct hin hout)
  have matchOrder (Ω' : CyclicPerm V) (on' : ∀ i, e i ∈ Ω'.bar)
      (order' : ∀ ⦃i j l⦄, i < j → j < l → Ω'.IsClockwise3 (e i) (e j) (e l))
      (h : Ω'.Crosses (e a) (e c) (e b) (e d)) :
      PairsCrossOn (discBd wall.receiverBox) (wall.receiverSlotPoints column (select a))
        (wall.receiverSlotPoints column (select c)) (wall.receiverSlotPoints column (select b))
        (wall.receiverSlotPoints column (select d)) := by
    have ac : a ≠ c := by
      intro eq
      rcases Ω'.crosses_iff_interval.1 h with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact ((Ω'.isClockwise3_iff.1 h.2).2.1 (congrArg e eq)).elim
    rcases lt_or_gt_of_ne ac with hlt | hlt
    · exact claim Ω' on' order' hlt h
    · exact GM06.CrossesOn.symm_left (claim Ω' on' order' hlt h.swap_left)
  rcases ordered with forward | reverse
  · exact matchOrder Ω on (@forward) cross
  · have rOn (i : Fin q) : e i ∈ Ω.reverse.bar := on i
    exact matchOrder Ω.reverse rOn (fun i j l h h' =>
      GM14.isClockwise3_reverse_iff.2 (Ω.isClockwise3_rotate (Ω.isClockwise3_rotate (reverse h h'))))
      ((GM14.crosses_reverse_iff Ω).2 cross)

/-- The literal catalogue rectangle and its full family of slots have
the registered top boundary assumed by the matching theorem. -/
theorem WallRectangle.receiver_slot_disc {m n : ℕ} (wall : WallRectangle m) (column : Fin n ↪ ℕ)
    (left : ∀ i, wall.left + 1 < column i) (right : ∀ i, column i < wall.right) :
    IsClosedDisc wall.receiverBox ∧ Convex ℝ wall.receiverBox ∧
      ∀ i, wall.receiverSlotPoints column i ∈ discBd wall.receiverBox := by
  have width : (wall.left : ℝ) + 8 < (wall.right : ℝ) := by exact_mod_cast wall.width
  have disc : IsClosedDisc wall.receiverBox ∧ discBd wall.receiverBox = frontier wall.receiverBox :=
    isClosedDisc_rect (by linarith) (by linarith)
  have convex : Convex ℝ wall.receiverBox :=
    ((convex_Icc _ _).is_linear_preimage (f := Complex.reLm) Complex.reLm.isLinear).inter
      ((convex_Icc _ _).is_linear_preimage (f := Complex.imLm) Complex.imLm.isLinear)
  refine ⟨disc.1, convex, fun i => ?_⟩
  rw [disc.2]
  have ha : (wall.left : ℝ) + 2 ≤ (column i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (left i))
  have hb : (column i : ℝ) + 1 ≤ (wall.right : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (right i))
  exact top_subset_frontier_rect (show (column i : ℝ) ∈
    Icc ((wall.left : ℝ) + 3 / 2) ((wall.right : ℝ) - 1 / 2) from ⟨by linarith, by linarith⟩)
    rfl (by linarith)

/-- Match the compact source boundary to the literal selected catalogue
slots. Alternation travels through the actual disjoint bank paths. -/
theorem receiver_gateway_slot_boundary {m n q k : ℕ} (wall : WallRectangle m)
    (column : Fin n ↪ ℕ) (mono : StrictMono column)
    (left : ∀ i, wall.left + 1 < column i) (right : ∀ i, column i < wall.right)
    {B : Set ℂ} (disc : IsClosedDisc B) (source : Fin (k + 3) ↪ ℂ)
    (sourceRim : ∀ i, source i ∈ discBd B)
    (sourceCross : ∀ i j l, 0 < i → i < j → j < l →
      PairsCrossOn (discBd B) (source 0) (source j) (source i) (source l))
    {N : Neighborhood V (Sym2 V)} (rural : N.IsRural) (a : Fin (k + 3) ↪ V)
    (aRim : ∀ i, a i ∈ N.Ω.bar)
    (aOrder : ∀ ⦃i j l⦄, i < j → j < l → N.Ω.IsClockwise3 (a i) (a j) (a l))
    (foot : Fin n ↪ V) (select : Fin q ↪ Fin n) (inc : StrictMono select)
    (on : ∀ i, foot (select i) ∈ N.Ω₀.bar)
    (order : (∀ ⦃i j l⦄, i < j → j < l → N.Ω₀.IsClockwise3 (foot (select i)) (foot (select j)) (foot (select l))) ∨
      (∀ ⦃i j l⦄, i < j → j < l → N.Ω₀.IsClockwise3 (foot (select l)) (foot (select j)) (foot (select i))))
    (chosen : Fin (k + 3) ↪ Fin q) (R : Fin (k + 3) → Graph V (Sym2 V))
    (path : ∀ i, IsGraphPathWithEnds N.G (R i) (a i) (foot (select (chosen i))))
    (apart : Pairwise fun i j => Disjoint (R i).vertexSet (R j).vertexSet) :
    ∃ θ : discBd B ≃ₜ discBd wall.receiverBox, ∀ i,
      (θ ⟨source i, sourceRim i⟩).val = wall.receiverSlotPoints column (select (chosen i)) := by
  let target := chosen.trans (select.trans (wall.receiverSlotPoints column))
  obtain ⟨targetDisc, _, slotsOn⟩ := wall.receiver_slot_disc column left right
  have intoInterval {a b c : V} (cw : N.Ω.IsClockwise3 a b c) : b ∈ N.Ω.interval a c := by
    obtain ⟨ab, _, bc, _, hb, _, _, _, _⟩ := N.Ω.isClockwise3_iff.1 cw
    exact ⟨⟨hb, fun h => h.elim ab.symm bc⟩, cw⟩
  have targetCross (i j l : Fin (k + 3)) (hi : 0 < i) (ij : i < j) (jl : j < l) :
      PairsCrossOn (discBd wall.receiverBox) (target 0) (target j) (target i) (target l) := by
    have crossA : N.Ω.Crosses (a 0) (a j) (a i) (a l) :=
      N.Ω.crosses_iff_interval.2 (Or.inl ⟨intoInterval (aOrder hi ij),
        intoInterval (N.Ω.isClockwise3_rotate (aOrder (hi.trans ij) jl))⟩)
    have crossFoot := (crosses_outer_iff_crosses_inner_of_disjoint_paths rural
      (path 0) (aRim 0) (on (chosen 0))
      (path i) (aRim i) (on (chosen i))
      (path j) (aRim j) (on (chosen j))
      (path l) (aRim l) (on (chosen l))
      (apart hi.ne) (apart (hi.trans ij).ne) (apart ((hi.trans ij).trans jl).ne)
      (apart ij.ne) (apart (ij.trans jl).ne) (apart jl.ne)).1 crossA
    exact receiver_paired_slot_alternation wall column mono left right N.Ω₀ foot select inc on order crossFoot
  obtain ⟨α⟩ := disc.isOArc_discBd
  obtain ⟨β⟩ := targetDisc.isOArc_discBd
  obtain ⟨α, s, α₀, hs, hs₀, hα⟩ := chart_of_registered_boundary α source sourceRim sourceCross
  obtain ⟨β, t, β₀, ht, ht₀, hβ⟩ := chart_of_registered_boundary β target
    (fun i => slotsOn (select (chosen i))) targetCross
  obtain ⟨σ, σ₀, σs⟩ := circle_match_ordered s t hs ht hs₀ ht₀
  refine ⟨α.symm.trans (σ.trans β), ?_⟩
  intro i
  change (β (σ (α.symm ⟨source i, sourceRim i⟩))).val = target i
  cases i using Fin.cases with
  | zero =>
    have h : (⟨source 0, sourceRim 0⟩ : discBd B) = α 1 := Subtype.ext α₀.symm
    rw [h, α.symm_apply_apply, σ₀, β₀]
  | succ i =>
    have h : (⟨source i.succ, sourceRim i.succ⟩ : discBd B) = α (ee (s i)) := Subtype.ext (hα i).symm
    rw [h, α.symm_apply_apply, σs, hβ]

/-- Read the actual bank's source order in the same chart as the compact
source drawing. -/
theorem receiver_bank_source_chart {S : Type} [TopologicalSpace S]
    {A : Set S} {B : Set ℂ} (compact : IsCompact (discBd A)) (e : S → ℂ)
    (cont : Continuous e) (inj : InjOn e A) (boundary : discBd B = e '' discBd A)
    {Ω : CyclicPerm V} (ν : V → S) (φ : Circle ≃ₜ discBd A)
    (agree : AgreesWithOArcHomeo ν Ω (discBd A) φ) (distinct : InjOn ν Ω.bar) :
    ∃ ψ : Circle ≃ₜ discBd B, AgreesWithOArcHomeo (e ∘ ν) Ω (discBd B) ψ ∧
      InjOn (e ∘ ν) Ω.bar := by
  let : CompactSpace (discBd A) := isCompact_iff_compactSpace.1 compact
  let map (v : discBd A) : discBd B := ⟨e v.val, boundary.symm ▸ mem_image_of_mem e v.property⟩
  have mapCont : Continuous map := (cont.comp continuous_subtype_val).subtype_mk _
  have mapInj : Function.Injective map := fun u v eq =>
    Subtype.ext (inj (discBd_subset A u.property) (discBd_subset A v.property) (congrArg Subtype.val eq))
  have mapOnto : Function.Surjective map := by
    intro v
    have image : v.val ∈ e '' discBd A := boundary ▸ v.property
    obtain ⟨x, hx, eq⟩ := image
    exact ⟨⟨x, hx⟩, Subtype.ext eq⟩
  let I := (mapCont.isClosedEmbedding mapInj).isEmbedding.toHomeomorphOfSurjective mapOnto
  let ψ := φ.trans I
  have location (z : Circle) : (ψ z).val = e (φ z).val := rfl
  refine ⟨ψ, ⟨fun v hv => boundary.symm ▸ mem_image_of_mem e (agree.1 v hv), ?_⟩, ?_⟩
  · intro a b c cw
    obtain ⟨s, t, u, st, tu, us, sa, tb, uc⟩ := agree.2 a b c cw
    exact ⟨s, t, u, st, tu, us, (location _).trans (congrArg e sa), (location _).trans (congrArg e tb),
      (location _).trans (congrArg e uc)⟩
  · intro u hu v hv eq
    exact distinct hu hv (inj (discBd_subset A (agree.1 u hu)) (discBd_subset A (agree.1 v hv)) eq)

private theorem receiver_cross_of_registered_points {Ω : CyclicPerm V} {B : Set ℂ}
    {ν : V → ℂ} {φ : Circle ≃ₜ discBd B}
    (agree : AgreesWithOArcHomeo ν Ω (discBd B) φ) (inj : InjOn ν Ω.bar)
    {a b c d : V} (ha : a ∈ Ω.bar) (hb : b ∈ Ω.bar) (hc : c ∈ Ω.bar) (hd : d ∈ Ω.bar)
    (cross : Ω.Crosses a c b d) : PairsCrossOn (discBd B) (ν a) (ν c) (ν b) (ν d) := by
  classical
  let labels (v : V) : Set ℂ := if v ∈ Ω.bar then {ν v} else ∅
  have forced {v : V} {z : ℂ} (h : z ∈ labels v) : v ∈ Ω.bar ∧ z = ν v := by
    by_cases hv : v ∈ Ω.bar
    · exact ⟨hv, by simpa only [labels, ite_eq_left hv, mem_singleton_iff] using h⟩
    · simp only [labels, ite_eq_right hv, mem_empty_iff_false] at h
  have contains {v : V} (h : v ∈ Ω.bar) : ν v ∈ labels v := by
    simp only [labels, ite_eq_left h, mem_singleton_iff]
  have labeled : SetAgreesWithOArcHomeo labels Ω (discBd B) φ := by
    refine ⟨fun v hv p hp => (forced hp).2.symm ▸ agree.1 v hv, ?_⟩
    intro u v w cw
    obtain ⟨a, b, c, hab, hbc, hca, eqA, eqB, eqC⟩ := agree.2 u v w cw
    obtain ⟨_, _, _, hu, hv, hw, _⟩ := Ω.isClockwise3_iff.1 cw
    exact ⟨a, b, c, hab, hbc, hca, eqA.symm ▸ contains hu, eqB.symm ▸ contains hv, eqC.symm ▸ contains hw⟩
  exact pairsCrossOn_of_crosses_set (ν := labels)
    (fun h h' => (forced h).2.trans (forced h').2.symm)
    (fun h h' => inj (forced h).1 (forced h').1 ((forced h).2.symm.trans (forced h').2))
    labeled cross (contains ha) (contains hc) (contains hb) (contains hd)

private theorem receiver_small_boundary_chart {m : ℕ} {B : Set ℂ}
    (α : Circle ≃ₜ discBd B) (points : Fin (m + 1) ↪ ℂ)
    (on : ∀ i, points i ∈ discBd B) (small : m ≤ 1) :
    ∃ (β : Circle ≃ₜ discBd B) (s : Fin m → ℝ), (β 1).val = points 0 ∧
      StrictMono s ∧ (∀ i, s i ∈ Ioo 0 1) ∧ ∀ i, (β (ee (s i))).val = points i.succ := by
  let z (i : Fin (m + 1)) := α.symm ⟨points i, on i⟩
  have atZ (i : Fin (m + 1)) : (α (z i)).val = points i := by simp [z]
  have zInj : Function.Injective z := fun i j eq => points.injective ((atZ i).symm.trans
    ((congrArg (fun t : Circle => (α t).val) eq).trans (atZ j)))
  let β : Circle ≃ₜ discBd B := (Homeomorph.mulLeft (z 0)).trans α
  let s (i : Fin m) := (z 0).angleDiff (z i.succ) / (2 * Real.pi)
  have twoPi : 0 < 2 * Real.pi := by positivity
  refine ⟨β, s, ?_, ?_, ?_, ?_⟩
  · change (α (z 0 * 1)).val = points 0
    rw [mul_one, atZ]
  · intro i j lt
    have hi := i.isLt
    have hj := j.isLt
    have lt : i.val < j.val := lt
    omega
  · intro i
    exact ⟨div_pos (Circle.angleDiff_pos (zInj.ne (Fin.succ_ne_zero i).symm)) twoPi,
      (div_lt_one twoPi).2 (Circle.angleDiff_lt_two_pi _ _)⟩
  · intro i
    have align : ee (s i) * z 0 = z i.succ := by
      change Circle.exp (2 * Real.pi * ((z 0).angleDiff (z i.succ) / (2 * Real.pi))) * z 0 = _
      rw [mul_div_cancel₀ _ twoPi.ne']
      exact Circle.exp_angleDiff_mul
    change (α (z 0 * ee (s i))).val = points i.succ
    rw [mul_comm, align, atZ]

/-- Register the compact labelled template at precisely the matched
catalogue slots. The number of active ports can be zero, one or two. -/
theorem receiver_gateway_polygonal_registration {m n q t u : ℕ} (wall : WallRectangle m)
    (column : Fin n ↪ ℕ) (mono : StrictMono column)
    (left : ∀ i, wall.left + 1 < column i) (right : ∀ i, column i < wall.right)
    {B : Set ℂ} (disc : IsClosedDisc B) {J : SimpleGraph (Fin u)}
    (drawing : PlaneEmbedding J univ) (mark : Fin t ↪ Fin u) (options : Fin n → Option (Fin u))
    (inside : drawing.U ⊆ interior B ∪ range (drawing.pt ∘ mark))
    {N : Neighborhood V (Sym2 V)} (rural : N.IsRural) (a : Fin t ↪ V)
    (aRim : ∀ i, a i ∈ N.Ω.bar)
    (aOrder : ∀ ⦃i j l⦄, i < j → j < l → N.Ω.IsClockwise3 (a i) (a j) (a l))
    (ν : V → ℂ) (φ : Circle ≃ₜ discBd B) (agree : AgreesWithOArcHomeo ν N.Ω (discBd B) φ)
    (νInj : InjOn ν N.Ω.bar) (point : ∀ i, drawing.pt (mark i) = ν (a i))
    (foot : Fin n ↪ V) (select : Fin q ↪ Fin n) (inc : StrictMono select)
    (on : ∀ i, foot (select i) ∈ N.Ω₀.bar)
    (order : (∀ ⦃i j l⦄, i < j → j < l → N.Ω₀.IsClockwise3 (foot (select i)) (foot (select j)) (foot (select l))) ∨
      (∀ ⦃i j l⦄, i < j → j < l → N.Ω₀.IsClockwise3 (foot (select l)) (foot (select j)) (foot (select i))))
    (chosen : Fin t ↪ Fin q)
    (registered : ∀ i v, options i = some v → ∃ j, select (chosen j) = i ∧ mark j = v)
    (R : Fin t → Graph V (Sym2 V))
    (path : ∀ i, IsGraphPathWithEnds N.G (R i) (a i) (foot (select (chosen i))))
    (apart : Pairwise fun i j => Disjoint (R i).vertexSet (R j).vertexSet) :
    HasPolygonalRegistration (interior wall.receiverBox ∪ range (wall.receiverSlotPoints column))
      (wall.receiverSlotPoints column) J options := by
  let src : Fin t ↪ ℂ := ⟨drawing.pt ∘ mark, fun i j eq =>
    mark.injective (drawing.injOn (mem_univ _) (mem_univ _) eq)⟩
  let dst : Fin t ↪ ℂ := chosen.trans (select.trans (wall.receiverSlotPoints column))
  obtain ⟨targetDisc, convex, slotsOn⟩ := wall.receiver_slot_disc column left right
  have srcRim (i : Fin t) : src i ∈ discBd B := by
    change drawing.pt (mark i) ∈ discBd B
    rw [point]
    exact agree.1 _ (aRim i)
  have dstRim (i : Fin t) : dst i ∈ discBd wall.receiverBox := slotsOn (select (chosen i))
  have inInterval {u v w : V} (cw : N.Ω.IsClockwise3 u v w) : v ∈ N.Ω.interval u w := by
    obtain ⟨uv, _, vw, _, hv, _, _, _, _⟩ := N.Ω.isClockwise3_iff.1 cw
    exact ⟨⟨hv, fun h => h.elim uv.symm vw⟩, cw⟩
  have matching : ∃ θ : discBd B ≃ₜ discBd wall.receiverBox, ∀ i,
      (θ ⟨src i, srcRim i⟩).val = dst i := by
    rcases t with _ | t
    · obtain ⟨α⟩ := disc.isOArc_discBd
      obtain ⟨β⟩ := targetDisc.isOArc_discBd
      exact ⟨α.symm.trans β, fun i => i.elim0⟩
    · by_cases large : 2 ≤ t
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le large
        have eq : t = k + 2 := hk.trans (Nat.add_comm _ _)
        clear hk
        subst t
        have crossing (i j l : Fin (k + 3)) (hi : 0 < i) (ij : i < j) (jl : j < l) :
            PairsCrossOn (discBd B) (src 0) (src j) (src i) (src l) := by
          have alt : N.Ω.Crosses (a 0) (a j) (a i) (a l) :=
            N.Ω.crosses_iff_interval.2 (Or.inl ⟨inInterval (aOrder hi ij),
              inInterval (N.Ω.isClockwise3_rotate (aOrder (hi.trans ij) jl))⟩)
          change PairsCrossOn (discBd B) (drawing.pt (mark 0)) (drawing.pt (mark j))
            (drawing.pt (mark i)) (drawing.pt (mark l))
          rw [point 0, point j, point i, point l]
          exact receiver_cross_of_registered_points agree νInj (aRim 0) (aRim i) (aRim j) (aRim l) alt
        exact receiver_gateway_slot_boundary wall column mono left right disc src srcRim crossing
          rural a aRim aOrder foot select inc on order chosen R path apart
      · obtain ⟨α⟩ := disc.isOArc_discBd
        obtain ⟨β⟩ := targetDisc.isOArc_discBd
        obtain ⟨α, s, α₀, hs, hs₀, hα⟩ := receiver_small_boundary_chart α src srcRim (by omega)
        obtain ⟨β, v, β₀, hv, hv₀, hβ⟩ := receiver_small_boundary_chart β dst dstRim (by omega)
        obtain ⟨σ, σ₀, σs⟩ := circle_match_ordered s v hs hv hs₀ hv₀
        refine ⟨α.symm.trans (σ.trans β), ?_⟩
        intro i
        change (β (σ (α.symm ⟨src i, srcRim i⟩))).val = dst i
        cases i using Fin.cases with
        | zero =>
          have h : (⟨src 0, srcRim 0⟩ : discBd B) = α 1 := Subtype.ext α₀.symm
          rw [h, α.symm_apply_apply, σ₀, β₀]
        | succ i =>
          have h : (⟨src i.succ, srcRim i.succ⟩ : discBd B) = α (ee (s i)) := Subtype.ext (hα i).symm
          rw [h, α.symm_apply_apply, σs, hβ]
  obtain ⟨θ, lands⟩ := matching
  exact receiver_polygonal_registration_of_matched_boundary disc targetDisc convex drawing
    (wall.receiverSlotPoints column) options mark (select ∘ chosen) registered inside θ srcRim lands

end Paper2.HighTangle
