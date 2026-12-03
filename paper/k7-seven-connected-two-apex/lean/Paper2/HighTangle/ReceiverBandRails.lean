module

public import Paper2.HighTangle.ReceiverGenuineBand
public import Paper2.HighTangle.ReceiverGateways
public import Paper2.HighTangle.CycleSplice
public import Paper2.HighTangle.DrawnPaths
public import Paper2.HighTangle.TerminalAnnulus
public import Paper2.HighTangle.ReceiverRailedAnnulus
import Paper2.HighTangle.WheelRails
import Paper2.HighTangle.ReceiverReconstructedNest
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM14.Section3
import GraphMinor.GM09.Section11b
import GraphMinor.Planar.Defs

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.GM09 GraphMinor.GM09.PlanarNests GraphMinor.Surface

variable {V S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
private theorem vertex_on_registered_rim {X R : Graph V (Sym2 V)} (Γ : GraphDrawing X S)
    (sub : R ≤ X) {v : X.vertexSet} :
    (Γ.iso.vertexEquiv v).val ∈ graphDrawingSubgraphU Γ R ↔ v.val ∈ R.vertexSet := by
  refine ⟨fun h => mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ sub v.2 ?_,
    fun h => graphDrawingVertexSet_subset_subgraphU_of_mem Γ h ⟨v.2, rfl⟩⟩
  rw [graphDrawingVertexSet_eq_singleton Γ v.2]
  exact singleton_subset_iff.2 h

/-- A genuine ring separates strict interior vertices from vertices
outside its closed disc, on the literal underlying graph. -/
theorem receiver_boundary_of_drawn_guard (surface : IsClosedSurface S)
    {X R : Graph V (Sym2 V)} (Γ : GraphDrawing X S) (rX : R ≤ X)
    {A : Set S} (disc : IsClosedDisc A) (rim : discBd A = graphDrawingSubgraphU Γ R) :
    boundary X.toSimpleGraph {v | (Γ.iso.vertexEquiv v).val ∈ interior A} ⊆
      {v | v.val ∈ R.vertexSet} := by
  rintro v ⟨outside, w, inside, _, e, link⟩
  have front : frontier A = graphDrawingSubgraphU Γ R :=
    (GM14.IsClosedDisc.frontier_eq_discBd surface disc).trans rim
  by_contra notOn
  have vOut : (Γ.iso.vertexEquiv v).val ∉ A := by
    intro hv
    exact notOn ((vertex_on_registered_rim Γ rX).1 (front ▸ ⟨subset_closure hv, outside⟩))
  let L := (Γ.iso.edgeEquiv ⟨e, link.edge_mem⟩).val
  have edge : L ∈ Γ.drawing.E := (Γ.iso.edgeEquiv ⟨e, link.edge_mem⟩).property
  have vL := graphDrawingVertexSet_subset_closure_edge Γ link (show
    (Γ.iso.vertexEquiv v).val ∈ graphDrawingVertexSet Γ v.val from ⟨v.2, rfl⟩)
  have wL := graphDrawingVertexSet_subset_closure_edge Γ link.symm (show
    (Γ.iso.vertexEquiv w).val ∈ graphDrawingVertexSet Γ w.val from ⟨w.2, rfl⟩)
  rw [graphDrawingEdgeSet_eq Γ link.edge_mem] at vL wL
  have away := (GM14.edge_subset_or_disjoint_of_isOArc
    ((GM14.IsClosedDisc.frontier_eq_discBd surface disc).symm ▸ disc.isOArc_discBd)
    (front.symm ▸ graphDrawingSubgraphU_subset_drawing_U Γ R) edge).resolve_left
      (fun h => vOut (closure_minimal (h.trans disc.isClosed.frontier_subset) disc.isClosed vL))
  rcases GM14.subset_or_disjoint_of_frontier disc.isClosed edge.2.2.1.isConnected.isPreconnected away with h | h
  · exact vOut (closure_minimal h disc.isClosed vL)
  · exact (closure_minimal
      (fun _ hz hi => disjoint_left.1 h hz (interior_subset hi)) isOpen_interior.isClosed_compl wL) inside

/-- Every host neighbour of a point strictly between two drawn rims
lies in the same closed band when all its incident edges are drawn. -/
theorem receiver_neighbor_of_strict_band_vertex (surface : IsClosedSurface S)
    {G : SimpleGraph V} {L T R₀ R₁ : Graph V (Sym2 V)} (Γ : GraphDrawing L S)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (cover : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (r₀ : R₀ ≤ L) (r₁ : R₁ ≤ L) {A B : Set S}
    (inner : IsClosedDisc A) (outer : IsClosedDisc B)
    (rim₀ : discBd A = graphDrawingSubgraphU Γ R₀)
    (rim₁ : discBd B = graphDrawingSubgraphU Γ R₁)
    {x : V} (y : L.vertexSet) (drawn : y.val ∉ T.vertexSet)
    (location : (Γ.iso.vertexEquiv y).val ∈ interior B \ A) (edge : G.Adj x y.val) :
    ∃ h : x ∈ L.vertexSet, (Γ.iso.vertexEquiv ⟨x, h⟩).val ∈ B \ interior A := by
  have hostLink : (Graph.ofSimpleGraph G).IsLink s(x, y.val) x y.val :=
    ⟨rfl, G.mem_edgeSet.2 edge⟩
  have he : s(x, y.val) ∈ L.edgeSet :=
    (show s(x, y.val) ∈ L.edgeSet ∪ T.edgeSet from cover.symm ▸ hostLink.edge_mem).resolve_right
      (fun h => drawn ((rest.isLink_iff h).2 hostLink).right_mem)
  have link := (host.isLink_iff he).2 hostLink
  let z : L.vertexSet := ⟨x, link.left_mem⟩
  have adj : L.toSimpleGraph.Adj z y :=
    ⟨fun eq => edge.ne (congrArg (fun v : L.vertexSet => v.val) eq), _, link⟩
  refine ⟨z.2, ?_, ?_⟩
  · by_contra outside
    have boundaryZ : z ∈ boundary L.toSimpleGraph {v | (Γ.iso.vertexEquiv v).val ∈ interior B} :=
      ⟨fun h => outside (interior_subset h), y, location.1, adj⟩
    have on := receiver_boundary_of_drawn_guard surface Γ r₁ outer rim₁ boundaryZ
    exact outside (discBd_subset B (rim₁.symm ▸ (vertex_on_registered_rim Γ r₁).2 on))
  · intro inside
    have boundaryY : y ∈ boundary L.toSimpleGraph {v | (Γ.iso.vertexEquiv v).val ∈ interior A} :=
      ⟨fun h => location.2 (interior_subset h), z, inside, adj.symm⟩
    have on := receiver_boundary_of_drawn_guard surface Γ r₀ inner rim₀ boundaryY
    exact location.2 (discBd_subset A (rim₀.symm ▸ (vertex_on_registered_rim Γ r₀).2 on))

private theorem receiver_uncap_walk {J : SimpleGraph V} {B : Set V} {Q : Set (Option V)}
    {x y : Option V} (P : ((addExteriorVertex J B).induce Q).spanningCoe.Walk x y)
    (start : x ∈ Q) (avoids : none ∉ Q) :
    ∃ a b : V, ∃ W : J.Walk a b, some a = x ∧ some b = y ∧ W.support.map some = P.support ∧
      ∀ v ∈ W.support, some v ∈ Q := by
  induction P with
  | @nil x =>
    cases x with
    | none => exact (avoids start).elim
    | some a =>
      exact ⟨a, a, .nil, rfl, rfl, rfl, fun w h => (List.mem_singleton.1 h).symm ▸ start⟩
  | @cons x z y e P ih =>
    have hz : z ∈ Q := by
      obtain ⟨_, _, z', _, _, eq⟩ := e
      exact eq ▸ z'.2
    obtain ⟨z₀, b, W, hZ, hb, same, stays⟩ := ih hz
    cases x with
    | none => exact (avoids start).elim
    | some a =>
      have e' : (addExteriorVertex J B).Adj (some a) z :=
        (spanningCoe_induce_le _ _) e
      have adj : J.Adj a z₀ := by
        change (addExteriorVertex J B).Adj (some a) (some z₀)
        rwa [hZ]
      refine ⟨a, b, .cons adj W, rfl, hb, ?_, ?_⟩
      · simp only [Walk.support_cons, List.map_cons, same]
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact start
        · exact stays w hw

/-- The genuine disc and its protected connected set force the prescribed
number of disjoint paths between the two literal rims. The paths are
on the original receiver labels and avoid the open protected disc. -/
theorem receiver_link_protected_disc_rims [Finite V] [Nonempty S] {G : SimpleGraph V}
    (surface : IsClosedSurface S) (sphere : IsSphere S) (ds : DS2003_disc) (degree : MinDegree G 6)
    {X R₀ R₁ : Graph V (Sym2 V)} (Γ : GraphDrawing X S) (host : X ≤ Graph.ofSimpleGraph G)
    (r₀ : R₀ ≤ X) (r₁ : R₁ ≤ X)
    {A D : Set S} (inner : IsClosedDisc A) (outer : IsClosedDisc D)
    (clear : Γ.drawing.U ⊆ (interior D)ᶜ) (inside : A ⊆ interior (interior D)ᶜ)
    (rim₀ : discBd A = graphDrawingSubgraphU Γ R₀)
    (rim₁ : discBd D = graphDrawingSubgraphU Γ R₁)
    (genuine : ∀ ⦃e v w⦄, v ∈ X.vertexSet \ R₁.vertexSet →
      (Graph.ofSimpleGraph G).IsLink e v w → X.IsLink e v w)
    (P : Set X.vertexSet) (connected : (X.toSimpleGraph.induce P).Connected)
    (hProtected : ∀ v ∈ P, (Γ.iso.vertexEquiv v).val ∈ interior A)
    (q k : ℕ) (size : k ≤ P.ncard) (large : (q - 1) ^ 2 + 6 * (q - 1) + 12 < 12 * k) :
    ∃ (a b : Fin q ↪ X.vertexSet) (Q : ∀ i, X.toSimpleGraph.Walk (a i) (b i)),
      (∀ i, (a i).val ∈ R₀.vertexSet ∧ (b i).val ∈ R₁.vertexSet ∧ (Q i).IsPath) ∧
      (Pairwise fun i j => Disjoint (walkVertices (Q i)) (walkVertices (Q j))) ∧
      ∀ i v, v ∈ walkVertices (Q i) → (Γ.iso.vertexEquiv v).val ∉ interior A := by
  classical
  let J := X.toSimpleGraph
  let Z : Set X.vertexSet := {v | v.val ∈ R₀.vertexSet}
  let B : Set X.vertexSet := {v | v.val ∈ R₁.vertexSet}
  let I : Set X.vertexSet := {v | (Γ.iso.vertexEquiv v).val ∈ interior A}
  let H := addExteriorVertex J B
  let C := (interior D)ᶜ
  obtain ⟨Cdisc, Cbord⟩ := sphere_exterior_disc surface sphere outer
  have bOut (v : X.vertexSet) (hv : v ∈ B) : (Γ.iso.vertexEquiv v).val ∉ interior C := by
    have hp : (Γ.iso.vertexEquiv v).val ∈ discBd D := rim₁.symm ▸
      (vertex_on_registered_rim Γ r₁).2 hv
    exact ((GM14.IsClosedDisc.frontier_eq_discBd surface Cdisc).symm ▸ Cbord.symm ▸ hp :
      (Γ.iso.vertexEquiv v).val ∈ frontier C).2
  have nb (v : X.vertexSet) (hv : v ∈ B) : v ∉ I :=
    fun hi => bOut v hv (inside (interior_subset hi))
  have nz (v : X.vertexSet) (hv : v ∈ Z) : v ∉ I := by
    have hp : (Γ.iso.vertexEquiv v).val ∈ discBd A := rim₀.symm ▸
      (vertex_on_registered_rim Γ r₀).2 hv
    exact ((GM14.IsClosedDisc.frontier_eq_discBd surface inner).symm ▸ hp :
      (Γ.iso.vertexEquiv v).val ∈ frontier A).2
  let Q₀ := (some '' I)ᶜ \ ({none} : Set (Option X.vertexSet))
  have inQ₀ {v : X.vertexSet} (hv : v ∉ I) : some v ∈ Q₀ := by
    refine ⟨?_, by simp⟩
    rintro ⟨u, hu, he⟩
    exact hv (Option.some.inj he ▸ hu)
  have guard : boundary H (some '' I) ⊆ some '' Z := by
    rintro v ⟨hv, _, ⟨w, hw, rfl⟩, adj⟩
    cases v with
    | none => exact (nb w adj hw).elim
    | some v =>
      have mem : v ∈ boundary J I := ⟨fun h => hv (mem_image_of_mem _ h), w, hw, adj⟩
      exact mem_image_of_mem _ (receiver_boundary_of_drawn_guard surface Γ r₀ inner rim₀ mem)
  have spoke (v : Option X.vertexSet) : H.Adj v none ↔ v ∈ some '' B := by
    cases v <;> simp [H, addExteriorVertex]
  obtain ⟨plan, deg⟩ := receiver_cap_genuine_disc surface sphere degree Γ host outer clear rim₁ genuine
  let protectHom : J.induce P →g H.induce (some '' P) :=
    ⟨fun x => ⟨some x.val, mem_image_of_mem _ x.2⟩, fun {_ _} h => h⟩
  have pConn : (H.induce (some '' P)).Connected :=
    connected.map protectHom (by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩)
  have pSize : k ≤ (some '' P).ncard := by
    rwa [ncard_image_of_injective _ (Option.some_injective _)]
  obtain ⟨W, apart⟩ : HasDisjointPaths (H.induce Q₀).spanningCoe (some '' Z) (some '' B) q :=
    protected_disc_has_annular_paths ds plan (some '' I) (some '' Z) (some '' B)
      (some '' P) none (by simp) (by rintro _ ⟨v, hv, rfl⟩; exact inQ₀ (nz v hv))
      (by rintro _ ⟨v, hv, rfl⟩; exact inQ₀ (nb v hv)) guard spoke deg
      (image_mono hProtected) pConn q k pSize large
  choose a b Q endpoints ends trace stays using fun i => receiver_uncap_walk (W i).walk
    (by
      obtain ⟨v, hv, he⟩ := (W i).first_mem
      exact he ▸ inQ₀ (nz v hv)) (by simp [Q₀])
  have hA (i : Fin q) : a i ∈ Z := by
    have h := (W i).first_mem
    rw [← endpoints i] at h
    obtain ⟨v, hv, he⟩ := h
    exact Option.some.inj he ▸ hv
  have hB (i : Fin q) : b i ∈ B := by
    have h := (W i).last_mem
    rw [← ends i] at h
    obtain ⟨v, hv, he⟩ := h
    exact Option.some.inj he ▸ hv
  have support (i : Fin q) {v : X.vertexSet} (hv : v ∈ walkVertices (Q i)) :
      some v ∈ (W i).walk.support := (trace i) ▸ List.mem_map.2 ⟨v, hv, rfl⟩
  have apart' : Pairwise fun i j => Disjoint (walkVertices (Q i)) (walkVertices (Q j)) :=
    fun _ _ h => disjoint_left.2 (fun _ hi hj => disjoint_left.1 (apart h) (support _ hi) (support _ hj))
  let a' : Fin q ↪ X.vertexSet := ⟨a, fun i j h => by
    by_contra ne
    exact disjoint_left.1 (apart' ne) (Q i).start_mem_support (h.symm ▸ (Q j).start_mem_support)⟩
  let b' : Fin q ↪ X.vertexSet := ⟨b, fun i j h => by
    by_contra ne
    exact disjoint_left.1 (apart' ne) (Q i).end_mem_support (h.symm ▸ (Q j).end_mem_support)⟩
  refine ⟨a', b', Q, fun i => ⟨hA i, hB i, ?_⟩, apart', fun i v hv hi => ?_⟩
  · apply (Walk.isPath_def (Q i)).2
    have hd : ((Q i).support.map some).Nodup := (trace i).symm ▸ (W i).isPath.support_nodup
    exact hd.of_map _
  · exact (stays i v hv).1 (mem_image_of_mem _ hi)

omit [T2Space S] in
private theorem receiver_vertex_of_agreeing_subgraph_traces {K X : Graph V (Sym2 V)}
    (Γ : GraphDrawing K S) (Δ : GraphDrawing X S) (sub : K ≤ X)
    (trace : ∀ R ≤ K, graphDrawingSubgraphU Δ R = graphDrawingSubgraphU Γ R)
    (v : K.vertexSet) :
    (Δ.iso.vertexEquiv ⟨v.val, sub.vertexSet_mono v.2⟩).val = (Γ.iso.vertexEquiv v).val := by
  let R := Graph.noEdge ({v.val} : Set V) (Sym2 V)
  have hR : R ≤ K := (Graph.noEdge_le_iff).2 (singleton_subset_iff.2 v.2)
  have one {J : Graph V (Sym2 V)} (Ψ : GraphDrawing J S) (hj : v.val ∈ J.vertexSet) :
      graphDrawingSubgraphU Ψ R = {(Ψ.iso.vertexEquiv ⟨v.val, hj⟩).val} := by
    rw [graphDrawingSubgraphU]
    change (⋃ x ∈ ({v.val} : Set V), graphDrawingVertexSet Ψ x) ∪
      (⋃ e ∈ (∅ : Set (Sym2 V)), closure (graphDrawingEdgeSet Ψ e)) = _
    rw [biUnion_singleton, biUnion_empty, union_empty, graphDrawingVertexSet_eq_singleton Ψ hj]
  have h := (one Δ (sub.vertexSet_mono v.2)).symm.trans ((trace R hR).trans (one Γ v.2))
  exact singleton_eq_singleton_iff.1 h

/-- The protected set from the selected cut survives the genuine corner
of the transported truncation and forces its full linkage on the old
host labels. All retained traces remain registered in the truncation. -/
theorem receiver_link_transported_protected_disc [Finite V] [Nonempty S] [CompactSpace S]
    {G : SimpleGraph V} (surface : IsClosedSurface S) (sphere : IsSphere S)
    (ds : DS2003_disc) (degree : MinDegree G 6)
    {L K T R₀ R₁ : Graph V (Sym2 V)} (Γ : GraphDrawing L S) (inside : GraphDrawing K S)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G)
    (cover : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (kL : K ≤ L) (traceK : ∀ R ≤ K, graphDrawingSubgraphU Γ R = graphDrawingSubgraphU inside R)
    {hole D A : Set S} (hHole : IsClosedDisc hole) (hD : IsClosedDisc D) (hA : IsClosedDisc A)
    (clear : Γ.drawing.U ⊆ (interior hole)ᶜ) (holeInside : hole ⊆ interior D)
    (shared : ∀ v : L.vertexSet, v.val ∈ T.vertexSet → (Γ.iso.vertexEquiv v).val ∈ hole)
    (r₁ : R₁ ≤ L) (rim₁ : discBd D = graphDrawingSubgraphU Γ R₁)
    (kSide : graphDrawingSubgraphU Γ K ⊆ Dᶜ)
    (r₀ : R₀ ≤ K) (rim₀ : discBd A = graphDrawingSubgraphU inside R₀)
    (aSide : A ⊆ interior (interior D)ᶜ)
    (P : Set K.vertexSet) (connected : (K.toSimpleGraph.induce P).Connected)
    (protectPos : ∀ v ∈ P, (inside.iso.vertexEquiv v).val ∈ interior A)
    (q k : ℕ) (size : k ≤ P.ncard) (large : (q - 1) ^ 2 + 6 * (q - 1) + 12 < 12 * k) :
    ∃ (X : Graph V (Sym2 V)) (Δ : GraphDrawing X S) (_ : X ≤ L),
      Δ.drawing.U ⊆ (interior D)ᶜ ∧ R₀ ≤ X ∧ R₁ ≤ X ∧
      (∀ R ≤ X, graphDrawingSubgraphU Δ R = graphDrawingSubgraphU Γ R) ∧
      (∀ R ≤ L, graphDrawingSubgraphU Γ R ⊆ Dᶜ → R ≤ X) ∧
      ∃ (a b : Fin q ↪ X.vertexSet) (Q : ∀ i, X.toSimpleGraph.Walk (a i) (b i)),
        (∀ i, (a i).val ∈ R₀.vertexSet ∧ (b i).val ∈ R₁.vertexSet ∧ (Q i).IsPath) ∧
        (Pairwise fun i j => Disjoint (walkVertices (Q i)) (walkVertices (Q j))) ∧
        ∀ i v, v ∈ walkVertices (Q i) → (Δ.iso.vertexEquiv v).val ∉ interior A := by
  obtain ⟨X, _, Δ, xL, _, _, r₁X, stays, same, _, genuine, retains⟩ :=
    receiver_genuine_disc_of_transported_ring surface sphere Γ host rest cover hHole hD clear
      holeInside shared r₁ rim₁
  have kX : K ≤ X := retains K kL kSide
  have agrees (R : Graph V (Sym2 V)) (hR : R ≤ K) :
      graphDrawingSubgraphU Δ R = graphDrawingSubgraphU inside R :=
    (same R (hR.trans kX)).trans (traceK R hR)
  let lift : K.vertexSet ↪ X.vertexSet := ⟨fun v => ⟨v.val, kX.vertexSet_mono v.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun v : X.vertexSet => v.val) h)⟩
  let P' := lift '' P
  let map : K.toSimpleGraph.induce P →g X.toSimpleGraph.induce P' :=
    ⟨fun v => ⟨lift v.val, mem_image_of_mem _ v.2⟩, fun {v w} e => by
      have adj : K.toSimpleGraph.Adj v.val w.val := e
      obtain ⟨ne, f, link⟩ := adj
      exact ⟨fun eq => ne (lift.injective eq), f, kX.isLink_mono link⟩⟩
  have conn : (X.toSimpleGraph.induce P').Connected :=
    connected.map map (by rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  have pos : ∀ v ∈ P', (Δ.iso.vertexEquiv v).val ∈ interior A := by
    rintro _ ⟨v, hv, rfl⟩
    exact (receiver_vertex_of_agreeing_subgraph_traces inside Δ kX agrees v).symm ▸ protectPos v hv
  refine ⟨X, Δ, xL, stays, r₀.trans kX, r₁X, same, retains, ?_⟩
  exact receiver_link_protected_disc_rims surface sphere ds degree Δ (xL.trans host) (r₀.trans kX) r₁X
    hA hD stays aSide (rim₀.trans (agrees R₀ r₀).symm) (rim₁.trans (same R₁ r₁X).symm) genuine
    P' conn pos q k (by simpa only [P', ncard_image_of_injective _ lift.injective] using size) large

omit [T2Space S] in
/-- Read a genuine disc as a simple graph and send its walks back to the
host labels. The transfer preserves every drawn vertex and edge arc. -/
theorem receiver_surface_walks_on_host_labels [T1Space S]
    {G : SimpleGraph V} {X : Graph V (Sym2 V)}
    (Γ : GraphDrawing X S) (host : X ≤ Graph.ofSimpleGraph G) :
    ∃ F : SurfaceGraphDrawing S X.toSimpleGraph, F.drawing = Γ.drawing ∧
      (∀ x : X.vertexSet, F.vertexPoint x = (Γ.iso.vertexEquiv x).val) ∧
      ∃ f : X.toSimpleGraph →g G, (∀ x : X.vertexSet, f x = x.val) ∧
        ∀ {a b : X.vertexSet} (W : X.toSimpleGraph.Walk a b),
          let R := receiverLabelSubgraph (W.map f).toSubgraph
          R ≤ X ∧ graphDrawingSubgraphU Γ R = (GM11.walkDrawing F.drawing (F.walk W)).U := by
  obtain ⟨e, pos⟩ := receiver_toSimpleGraph_label_iso host
  let Δ := GraphDrawing.ofIso e Γ
  let F := SurfaceGraphDrawing.ofGraphDrawing Δ
  have point (x : X.vertexSet) : F.vertexPoint x = (Γ.iso.vertexEquiv x).val := by
    change (Γ.iso.vertexEquiv (e.vertexEquiv ⟨x, mem_univ x⟩)).val = _
    rw [pos]
  let f : X.toSimpleGraph →g G := ⟨Subtype.val, fun {_ _} e => by
    obtain ⟨_, _, link⟩ := e
    obtain ⟨he, adj⟩ := host.isLink_mono link
    exact G.mem_edgeSet.1 (he ▸ adj)⟩
  let emb : X.vertexSet ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have label (t : X.toSimpleGraph.edgeSet) : (e.edgeEquiv t).val = Sym2.map emb t.val := by
    obtain ⟨x, y, h⟩ := (Graph.ofSimpleGraph X.toSimpleGraph).exists_isLink_of_mem_edgeSet t.2
    have link := (e.isLink_iff t ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩).1 h
    rw [pos, pos] at link
    rw [show t.val = s(x, y) from h.1, Sym2.map_mk]
    exact (host.isLink_mono link).1
  have arcs (t : X.edgeSet) : ∃ t' : X.toSimpleGraph.edgeSet, Sym2.map emb t'.val = t.val ∧
      closure (Γ.iso.edgeEquiv t).val = closure (F.edge t').val := by
    let t' := e.edgeEquiv.symm t
    have eq : e.edgeEquiv t' = t := e.edgeEquiv.apply_symm_apply t
    refine ⟨t', (label t').symm.trans (congrArg Subtype.val eq), ?_⟩
    change closure (Γ.iso.edgeEquiv t).val = closure (Γ.iso.edgeEquiv (e.edgeEquiv t')).val
    rw [eq]
  refine ⟨F, rfl, point, f, fun _ => rfl, ?_⟩
  intro a b W R
  have vSet : R.vertexSet = emb '' walkVertices W := by
    change (W.map f).toSubgraph.verts = emb '' walkVertices W
    rw [Walk.verts_toSubgraph, Walk.support_map]
    ext x
    exact List.mem_map
  have eSet : R.edgeSet = Sym2.map emb '' {t | t ∈ W.edges} := by
    change (receiverLabelSubgraph (W.map f).toSubgraph).edgeSet = _
    rw [receiverLabelSubgraph_edgeSet]
    ext t
    rw [Walk.mem_edges_toSubgraph, Walk.edges_map]
    exact List.mem_map
  have below : R ≤ X := by
    apply (Compatible.of_le_le (receiverLabelSubgraph_le (W.map f).toSubgraph) host).le_iff.2
    constructor
    · rw [vSet]
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    · rw [eSet]
      rintro _ ⟨t, ht, rfl⟩
      let t' : X.toSimpleGraph.edgeSet := ⟨t, W.edges_subset_edgeSet ht⟩
      exact label t' ▸ (e.edgeEquiv t').2
  exact ⟨below, receiver_exact_walk_trace F emb Γ below W vSet eSet
    (fun x => ⟨x, rfl, (point x).symm⟩) arcs⟩

omit [T2Space S] in
/-- Read a genuine disc in the simple-graph convention without changing its
drawn points. The vertex labels remain the actual retained host vertices. -/
theorem receiver_surface_drawing_on_disc_labels [T1Space S]
    {G : SimpleGraph V} {X : Graph V (Sym2 V)} (Γ : GraphDrawing X S) (host : X ≤ Graph.ofSimpleGraph G) :
    ∃ F : SurfaceGraphDrawing S X.toSimpleGraph, F.drawing = Γ.drawing ∧
      ∀ x : X.vertexSet, F.vertexPoint x = (Γ.iso.vertexEquiv x).val := by
  obtain ⟨F, drawing, points, _⟩ := receiver_surface_walks_on_host_labels Γ host
  exact ⟨F, drawing, points⟩

/-- Injective relabelling keeps the literal intersections of path and
cycle subgraphs, including their shared edges. -/
theorem receiver_map_subgraph_inf {U : Type} {J : SimpleGraph U} {G : SimpleGraph V}
    (f : J →g G) (inj : Function.Injective f) (A B : J.Subgraph) :
    (A ⊓ B).map f = A.map f ⊓ B.map f := by
  refine SimpleGraph.Subgraph.ext ?_ (funext₂ fun x y => propext ?_)
  · change f '' (A.verts ∩ B.verts) = f '' A.verts ∩ f '' B.verts
    exact Set.image_inter inj
  · simp only [SimpleGraph.Subgraph.map_adj, SimpleGraph.Subgraph.inf_adj]
    constructor
    · rintro ⟨u, v, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨⟨u, v, ha, rfl, rfl⟩, ⟨u, v, hb, rfl, rfl⟩⟩
    · rintro ⟨⟨u, v, ha, rfl, rfl⟩, u', v', hb, eq₁, eq₂⟩
      exact ⟨u, v, ⟨ha, inj eq₁ ▸ inj eq₂ ▸ hb⟩, rfl, rfl⟩

private theorem receiver_cycle_trace {G : SimpleGraph V} (F : SurfaceGraphDrawing S G)
    {R : Drawing S} (sub : R.IsSubdrawing F.drawing) (circuit : R.IsCircuit) :
    ∃ u, ∃ W : G.Walk u u, W.IsCycle ∧ R = GM11.walkDrawing F.drawing (F.walk W) ∧
      R.V = F.vertexPoint '' walkVertices W := by
  obtain ⟨u, W, path, verts, edges⟩ := F.cycle_of_subdrawing sub circuit
  refine ⟨u, W, path, ?_, verts⟩
  apply Drawing.ext_of_V_E
  · rw [verts, GM11.walkDrawing_V, F.walk_support]
    ext x
    exact List.mem_map.symm
  · rw [edges, GM11.walkDrawing_E, F.walk_edges]
    ext x
    exact List.mem_map.symm

private theorem receiver_rim_path_prefix [Finite V] {G : SimpleGraph V}
    (F : SurfaceGraphDrawing S G) {a b c : V} (W : G.Walk a b) (simple : W.IsPath)
    (C : G.Walk c c) (finish : b ∈ C.support) :
    ∃ y, ∃ P : G.Walk a y, P.IsPath ∧ y ∈ C.support ∧
      walkVertices P ⊆ walkVertices W ∧
      (GM11.walkDrawing F.drawing (F.walk P)).U ∩ (GM11.walkDrawing F.drawing (F.walk C)).U =
        {F.vertexPoint y} := by
  classical
  let B := (Set.toFinite (walkVertices C)).toFinset
  have hit : (B.filter fun x => x ∈ W.support).Nonempty :=
    ⟨b, Finset.mem_filter.2 ⟨(Set.toFinite (walkVertices C)).mem_toFinset.2 finish, W.end_mem_support⟩⟩
  obtain ⟨y, yB, yW, first⟩ := W.exists_mem_support_forall_mem_support_imp_eq B hit
  have yC : y ∈ C.support := (Set.toFinite (walkVertices C)).mem_toFinset.1 yB
  let P := W.takeUntil y yW
  have only : walkVertices P ∩ walkVertices C = {y} := by
    apply subset_antisymm (fun x hx => first x ((Set.toFinite (walkVertices C)).mem_toFinset.2 hx.2) hx.1)
    exact singleton_subset_iff.2 ⟨P.end_mem_support, yC⟩
  refine ⟨y, P, simple.takeUntil yW, yC, fun _ hx => W.support_takeUntil_subset_support yW hx, ?_⟩
  rw [F.walk_trace_inter P C (walk_edges_disjoint_of_one_vertex P C only.subset), only, image_singleton]

/-- The working closed discs are nested in the same drawing in which
the receiver paths are rerouted. In this form the outer rim is already
the actual boundary of the capped disc. -/
theorem receiver_reroute_disc_band [ConnectedSpace S] [Finite V]
    (surface : IsClosedSurface S) (dkw : DKW2012_5_1)
    {G : SimpleGraph V} (F : SurfaceGraphDrawing S G) {Δ A : Set S}
    (outer : IsClosedDisc Δ) (drawn : F.drawing.U ⊆ Δ) (outerRim : discBd Δ ⊆ F.drawing.U)
    {q s : ℕ} (hq : 0 < q) (D : Fin (q + s + 3) → Set S)
    (discs : ∀ j, IsClosedDisc (D j)) (strict : ∀ j k, j < k → D j ⊆ interior (D k))
    (inside : ∀ j, D j ⊆ interior Δ) (rings : ∀ j, discBd (D j) ⊆ F.drawing.U)
    (guard : A ⊆ interior (D 0))
    (a : Fin q ↪ V) (b : Fin q → V) (P : ∀ i, G.Walk (a i) (b i))
    (simple : ∀ i, (P i).IsPath)
    (apart : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (starts : ∀ i, F.vertexPoint (a i) ∈ A) (ends : ∀ i, F.vertexPoint (b i) ∈ discBd Δ) :
    ∃ (R : Fin s → Drawing S) (u : Fin s → V) (C : ∀ j, G.Walk (u j) (u j))
      (z : Fin q ↪ V) (Q : Fin q → Drawing S) (W : ∀ i, G.Walk (a i) (z i)),
      (∀ j, (R j).IsSubdrawing F.drawing ∧ (R j).IsCircuit ∧ (R j).U ⊆ Δ \ discBd Δ ∧
        D 0 ⊆ interior (GM14.discIns Δ (R j))) ∧
      (∀ j, (C j).IsCycle ∧ R j = GM11.walkDrawing F.drawing (F.walk (C j))) ∧
      (Pairwise fun j k => Disjoint (R j).V (R k).V) ∧ Monotone (fun j => GM14.discIns Δ (R j)) ∧
      (∀ i, F.vertexPoint (z i) ∈ discBd Δ) ∧
      (∀ i, (Q i).IsSubdrawing F.drawing ∧ (W i).IsPath ∧
        Q i = GM11.walkDrawing F.drawing (F.walk (W i))) ∧
      (Pairwise fun i j => Disjoint (walkVertices (W i)) (walkVertices (W j))) ∧
      ∀ i j, IsDrawingPath (Drawing.inf F.drawing (R j) (Q i)) := by
  classical
  choose B circ sub rim using fun j => GM11.exists_circuit_of_oArc (discs j).isOArc_discBd (rings j)
  obtain ⟨O, circO, subO, rimO⟩ := GM11.exists_circuit_of_oArc outer.isOArc_discBd outerRim
  obtain ⟨_, H, _, Htrace, Hverts⟩ := receiver_cycle_trace F subO circO
  have bH (i : Fin q) : b i ∈ H.support := by
    have h : F.vertexPoint (b i) ∈ O.U := rimO.symm ▸ ends i
    have h' : F.vertexPoint (b i) ∈ O.V := by
      by_contra hn
      obtain ⟨e, he, hz⟩ := O.exists_edge_of_mem h hn
      exact ((subO.2 he).2.1 hz).2 (F.vertex (b i)).2
    have hit : F.vertexPoint (b i) ∈ F.vertexPoint '' walkVertices H := Hverts ▸ h'
    obtain ⟨v, hv, eq⟩ := hit
    exact F.vertexPoint_injective eq ▸ hv
  choose y P' isPath yH part meet using fun i => receiver_rim_path_prefix F (P i) (simple i) H (bH i)
  have ybd (i : Fin q) : F.vertexPoint (y i) ∈ discBd Δ := rimO ▸
    O.V_subset_U (Hverts.symm ▸ mem_image_of_mem _ (yH i))
  let X : Fin q ↪ S := a.trans ⟨F.vertexPoint, F.vertexPoint_injective⟩
  let Y : Fin q ↪ S := ⟨F.vertexPoint ∘ y, fun i j h => by
    by_contra ne
    have e := F.vertexPoint_injective h
    exact disjoint_left.1 (apart ne) (part i (P' i).end_mem_support)
      (e.symm ▸ part j (P' j).end_mem_support)⟩
  let J (i : Fin q) := GM11.walkDrawing F.drawing (F.walk (P' i))
  have jSub (i : Fin q) : (J i).IsSubdrawing F.drawing := GM11.walkDrawing_isSubdrawing ..
  have jPath (i : Fin q) : (J i).IsPathBetween (X i) (Y i) := by
    apply GM11.walkDrawing_isPathBetween
    rw [GraphWalk.IsSimple, F.walk_support]
    exact List.Nodup.map F.vertexPoint_injective (isPath i).support_nodup
  have jV (i : Fin q) : (J i).V = F.vertexPoint '' walkVertices (P' i) := by
    rw [GM11.walkDrawing_V, F.walk_support]
    ext x
    exact List.mem_map
  have jApart : Pairwise fun i j => Disjoint (J i).V (J j).V := by
    intro i j ne
    rw [jV, jV]
    exact disjoint_image_of_injective F.vertexPoint_injective ((apart ne).mono (part i) (part j))
  have disk (j : Fin (q + s + 3)) : GM14.discIns Δ (B j) = D j := by
    have dz : D j ⊆ Δ := (inside j).trans interior_subset
    exact ((GM14.discIns_spec outer (circ j) (rim j ▸ (discBd_subset _).trans dz)).2 _ dz
      (discs j) (rim j).symm).symm
  have bNest : GM09.PlanarNests.IsDiscNest F.drawing Δ (B 0) (B (Fin.last (q + s + 2))) B := by
    refine ⟨fun j => ⟨sub j, circ j, rim j ▸ (discBd_subset _).trans ((inside j).trans interior_subset)⟩,
      ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
    · have apart' : ∀ j k, j < k → Disjoint (B j).V (B k).V := by
        refine fun j k lt => disjoint_left.2 fun x hx hy => ?_
        have xj : x ∈ discBd (D j) := rim j ▸ (B j).V_subset_U hx
        have xk : x ∈ frontier (D k) :=
          (GM14.IsClosedDisc.frontier_eq_discBd surface (discs k)).symm ▸ rim k ▸ (B k).V_subset_U hy
        exact xk.2 (strict j k lt (discBd_subset _ xj))
      intro j k ne
      rcases lt_or_gt_of_ne ne with h | h
      · exact apart' j k h
      · exact (apart' k j h).symm
    · intro j k h
      change GM14.discIns Δ (B j) ⊆ GM14.discIns Δ (B k)
      rw [disk, disk]
      rcases h.lt_or_eq with h | rfl
      · exact (strict j k h).trans interior_subset
      · exact Subset.rfl
  have bAway (j : Fin (q + s + 3)) : Disjoint (B j).U (discBd Δ) := by
    refine disjoint_left.2 fun x hx hy => ?_
    exact ((GM14.IsClosedDisc.frontier_eq_discBd surface outer).symm ▸ hy : x ∈ frontier Δ).2
      (inside j (discBd_subset _ (rim j ▸ hx)))
  have bSize (j : Fin (q + s + 3)) : 2 ≤ (B j).V.ncard := by
    obtain ⟨_, W, cyc, _, hV⟩ := receiver_cycle_trace F (sub j) (circ j)
    have hlen := cyc.three_le_length
    have distinct : W.getVert 0 ≠ W.getVert 1 := fun h =>
      Nat.zero_ne_one (cycle_vertex_inj cyc (i := 0) (j := 1) (by omega) (by omega) h)
    have pair : ({W.getVert 0, W.getVert 1} : Set V) ⊆ walkVertices W :=
      insert_subset (W.getVert_mem_support 0) (singleton_subset_iff.2 (W.getVert_mem_support 1))
    rw [hV, ncard_image_of_injective _ F.vertexPoint_injective]
    simpa only [ncard_pair distinct] using ncard_le_ncard pair
  have jTouch (i : Fin q) : (J i).U ∩ discBd Δ = {Y i} := by
    change (GM11.walkDrawing F.drawing (F.walk (P' i))).U ∩ discBd Δ = {F.vertexPoint (y i)}
    rw [← rimO, Htrace]
    exact meet i
  obtain ⟨R, Q, Z, rc, rApart, mono, zRange, qPath, qApart, contacts, _⟩ :=
    annulus_on_paths_and_rings dkw surface outer hq B bNest bAway bSize
      (show D 0 ⊆ GM14.discIns Δ (B 0) by rw [disk]) X Y
      (fun i => guard (starts i)) J (fun i => ⟨jSub i, jPath i, (jSub i).U_subset.trans drawn⟩) jTouch jApart
  choose u C cyc traceC _ using fun j => receiver_cycle_trace F (rc j).1 (rc j).2.1
  have zLit (i : Fin q) : ∃ v : V, F.vertexPoint v = Z i := by
    obtain ⟨j, hj⟩ := (show Z i ∈ range Y from zRange ▸ mem_range_self i)
    exact ⟨y j, hj⟩
  choose z pos using zLit
  let z' : Fin q ↪ V := ⟨z, fun i j h => Z.injective
    ((pos i).symm.trans ((congrArg F.vertexPoint h).trans (pos j)))⟩
  have qPath' (i : Fin q) : (Q i).IsPathBetween (F.vertexPoint (a i)) (F.vertexPoint (z' i)) := by
    change (Q i).IsPathBetween (F.vertexPoint (a i)) (F.vertexPoint (z i))
    rw [pos]
    exact (qPath i).2
  choose W wPath wVerts wEdges using fun i => F.path_of_subdrawing_with_edges (qPath i).1 (qPath' i)
  refine ⟨R, u, C, z', Q, W, rc, fun j => ⟨cyc j, traceC j⟩, rApart, mono, ?_, ?_, ?_, contacts⟩
  · intro i
    have he : Z i ∈ range Y := zRange ▸ mem_range_self i
    obtain ⟨j, hj⟩ := he
    exact (pos i).symm ▸ hj ▸ ybd j
  · intro i
    refine ⟨(qPath i).1, wPath i, ?_⟩
    apply Drawing.ext_of_V_E
    · rw [wVerts, GM11.walkDrawing_V, F.walk_support]
      ext x
      exact List.mem_map.symm
    · rw [wEdges, GM11.walkDrawing_E, F.walk_edges]
      ext x
      exact List.mem_map.symm
  · intro i j ne
    apply (Set.disjoint_image_iff F.vertexPoint_injective).1
    rw [← wVerts, ← wVerts]
    exact qApart ne

/-- Disjoint rerouted rings bound strictly nested closed discs in the
interior of the same cap. -/
theorem receiver_strict_rerouted_ring_discs (surface : IsClosedSurface S) {H : Drawing S}
    {Δ : Set S} (outer : IsClosedDisc Δ) {s : ℕ} (R : Fin s → Drawing S)
    (drawn : ∀ j, (R j).IsSubdrawing H ∧ (R j).IsCircuit ∧ (R j).U ⊆ Δ \ discBd Δ)
    (apart : Pairwise fun j k => Disjoint (R j).V (R k).V)
    (mono : Monotone (fun j => GM14.discIns Δ (R j))) :
    let A := fun j => GM14.discIns Δ (R j)
    (∀ j, IsClosedDisc (A j) ∧ frontier (A j) = (R j).U ∧ A j ⊆ interior Δ) ∧
      ∀ j k, j < k → A j ⊆ interior (A k) := by
  intro A
  have spec (j : Fin s) : A j ⊆ Δ ∧ IsClosedDisc (A j) ∧ frontier (A j) = (R j).U := by
    obtain ⟨sub, disc, bd⟩ := (GM14.discIns_spec outer (drawn j).2.1
      ((drawn j).2.2.trans sdiff_subset)).1
    exact ⟨sub, disc, (GM14.IsClosedDisc.frontier_eq_discBd surface disc).trans bd⟩
  refine ⟨fun j => ⟨(spec j).2.1, (spec j).2.2, ?_⟩, ?_⟩
  · intro z hz
    by_contra hn
    have front : z ∈ frontier Δ := ⟨subset_closure ((spec j).1 hz), hn⟩
    have drawnZ : z ∈ (R j).U := (spec j).2.2 ▸
      frontier_inter_subset_frontier_of_subset (spec j).1 ⟨hz, front⟩
    exact ((drawn j).2.2 drawnZ).2 ((GM14.IsClosedDisc.frontier_eq_discBd surface outer) ▸ front)
  · intro j k lt x hx
    by_contra hn
    have h₁ : x ∈ frontier (A k) := ⟨subset_closure (mono lt.le hx), hn⟩
    have h₂ := frontier_inter_subset_frontier_of_subset (mono lt.le) ⟨hx, h₁⟩
    have hE := disjoint_E_of_disjoint_V (drawn j).1 (drawn k).1 (apart lt.ne)
    have hU : Disjoint (R j).U (R k).U := by
      rw [disjoint_iff_inter_eq_empty, GM14.U_inter_of_disjoint (drawn j).1 (drawn k).1 hE]
      exact (apart lt.ne).inter_eq
    exact disjoint_left.1 hU ((spec j).2.2 ▸ h₂) ((spec k).2.2 ▸ h₁)

private theorem receiver_trim_drawn_band
    (surface : IsClosedSurface S) (sphere : IsSphere S) {H L R P : Drawing S}
    (hL : L.IsSubdrawing H) (hR : R.IsSubdrawing H) (hP : P.IsSubdrawing H)
    {A B : Set S} (aDisc : IsClosedDisc A) (bDisc : IsClosedDisc B) (nest : A ⊆ interior B)
    (lRim : frontier A = L.U) (rRim : frontier B = R.U)
    {a b : S} (path : P.IsPathBetween a b) (start : a ∈ interior A) (finish : b ∉ B)
    (leftContact : IsDrawingPath (Drawing.inf H L P)) (rightContact : IsDrawingPath (Drawing.inf H R P)) :
    ∃ v ∈ L.V, ∃ w ∈ R.V, ∃ Q : Drawing S, Q.IsSubdrawing P ∧ Q.IsPathBetween v w ∧
      Q.V ∩ L.V = {v} ∧ Q.V ∩ R.V = {w} ∧ Q.U ⊆ B \ interior A ∧
      ∀ J : Drawing S, J.IsSubdrawing H → J.U ⊆ interior B \ A →
        Drawing.inf H Q J = Drawing.inf H P J := by
  obtain ⟨v, vL, E, T, _, _, eA, eContact, tSub, tPath, cover₀⟩ :=
    split_at_first_drawn_disc_contact hP hL aDisc.isClosed lRim path start
      (fun h => finish (interior_subset (nest h)))
  have vInterior : v ∈ interior B := nest (aDisc.isClosed.frontier_subset (lRim.symm ▸ L.V_subset_U vL))
  let B' := (interior B)ᶜ
  obtain ⟨bDisc', bBd'⟩ := sphere_exterior_disc surface sphere bDisc
  have rRim' : frontier B' = R.U :=
    (GM14.IsClosedDisc.frontier_eq_discBd surface bDisc').trans
      (bBd'.trans ((GM14.IsClosedDisc.frontier_eq_discBd surface bDisc).symm.trans rRim))
  have outside : b ∈ interior B' := (bDisc.isClosed.isOpen_compl.subset_interior_iff.2
    (compl_subset_compl.2 interior_subset)) finish
  have tH := tSub.trans hP
  obtain ⟨w, wR, E', M, _, _, eOutside, eContact', mSub, mPath', cover₁⟩ :=
    split_at_first_drawn_disc_contact tH hR bDisc'.isClosed rRim'
      (Drawing.IsPathBetween.symm tPath) outside (fun h => h vInterior)
  have mH := mSub.trans tH
  have leftT : Drawing.inf H T L = Drawing.inf H P L :=
    annular_intersection_retained hP tSub hL cover₀.subset (by
      intro z hz
      have eq : z = v := mem_singleton_iff.1 (eContact ▸ hz)
      exact eq.symm ▸ T.V_subset_U (path_start_mem tPath))
  have rightT : Drawing.inf H T R = Drawing.inf H P R :=
    annular_intersection_retained hP tSub hR cover₀.subset
      (fun z hz => ((rRim.symm ▸ hz.2 : z ∈ frontier B).2 (nest (eA hz.1))).elim)
  have leftM : Drawing.inf H M L = Drawing.inf H P L :=
    (annular_intersection_retained tH mSub hL cover₁.subset
      (fun z hz => (eOutside hz.1 (nest (aDisc.isClosed.frontier_subset (lRim.symm ▸ hz.2)))).elim)).trans leftT
  have rightM : Drawing.inf H M R = Drawing.inf H P R :=
    (annular_intersection_retained tH mSub hR cover₁.subset (by
      intro z hz
      have eq : z = w := mem_singleton_iff.1 (eContact' ▸ hz)
      exact eq.symm ▸ M.V_subset_U (path_start_mem mPath'))).trans rightT
  have dis : Disjoint L.U R.U := disjoint_left.2 fun z hx hy =>
    (rRim.symm ▸ hy : z ∈ frontier B).2 (nest (aDisc.isClosed.frontier_subset (lRim.symm ▸ hx)))
  obtain ⟨v', hv', w', hw', Q, sub, pathQ, qL, qR, retain⟩ :=
    trim_both_annulus_boundaries mH hL hR dis (Drawing.IsPathBetween.symm mPath') vL wR
      (by rw [leftM, Drawing.inf_comm hP hL]; exact leftContact)
      (by rw [rightM, Drawing.inf_comm hP hR]; exact rightContact)
  have qH := sub.trans mH
  have near := path_meets_at_start qH hL pathQ qL
  have far := path_meets_at_start qH hR (Drawing.IsPathBetween.symm pathQ) qR
  have v'U := Q.V_subset_U (path_start_mem pathQ)
  have w'U := Q.V_subset_U (path_start_mem (Drawing.IsPathBetween.symm pathQ))
  have distinct : v' ≠ w' := fun h => disjoint_left.1 dis (L.V_subset_U hv') (h.symm ▸ R.V_subset_U hw')
  have line := GM14.isLine_of_isPathBetween pathQ distinct
  have qB : Q.U ⊆ B := by
    have miss : Disjoint (Q.U \ {w'}) (frontier B) := by
      rw [rRim]
      exact disjoint_left.2 fun _ hx hz => hx.2 (far ▸ ⟨hx.1, hz⟩)
    rcases GM14.subset_or_disjoint_of_frontier bDisc.isClosed line.isPreconnected_diff_right miss with h | h
    · intro z hz
      by_cases eq : z = w'
      · exact eq.symm ▸ bDisc.isClosed.frontier_subset (rRim.symm ▸ R.V_subset_U hw')
      · exact h ⟨hz, eq⟩
    · exact (disjoint_left.1 h ⟨v'U, distinct⟩
        (interior_subset (nest (aDisc.isClosed.frontier_subset (lRim.symm ▸ L.V_subset_U hv'))))).elim
  have qA : Q.U ⊆ (interior A)ᶜ := by
    have miss : Disjoint (Q.U \ {v'}) (frontier A) := by
      rw [lRim]
      exact disjoint_left.2 fun _ hx hz => hx.2 (near ▸ ⟨hx.1, hz⟩)
    rcases GM14.subset_or_disjoint_of_frontier aDisc.isClosed line.isPreconnected_diff_left miss with h | h
    · exact ((rRim.symm ▸ R.V_subset_U hw' : w' ∈ frontier B).2
        (nest (h ⟨w'U, distinct.symm⟩))).elim
    · intro z hz hi
      by_cases eq : z = v'
      · exact (lRim.symm ▸ L.V_subset_U hv' : v' ∈ frontier A).2 (eq ▸ hi)
      · exact disjoint_left.1 h ⟨hz, eq⟩ (interior_subset hi)
  refine ⟨v', hv', w', hw', Q, sub.trans (mSub.trans tSub), pathQ, qL, qR,
    fun _ hz => ⟨qB hz, qA hz⟩, ?_⟩
  intro J jH jBand
  have lJ : Disjoint L.U J.U := disjoint_left.2 fun _ hx hy =>
    (jBand hy).2 (aDisc.isClosed.frontier_subset (lRim.symm ▸ hx))
  have rJ : Disjoint R.U J.U := disjoint_left.2 fun z hx hy =>
    (rRim.symm ▸ hx : z ∈ frontier B).2 (jBand hy).1
  exact (retain J jH lJ rJ).trans
    ((annular_intersection_retained tH mSub jH cover₁.subset
      (fun z hz => (eOutside hz.1 (jBand hz.2).1).elim)).trans
      (annular_intersection_retained hP tSub jH cover₀.subset
        (fun z hz => ((jBand hz.2).2 (eA hz.1)).elim)))

private theorem singleton_contact_is_path {H P C : Drawing S} (hP : P.IsSubdrawing H)
    (hC : C.IsSubdrawing H) {x y : S} (path : P.IsPathBetween x y)
    (touch : P.V ∩ C.V = {x}) :
    IsDrawingPath (Drawing.inf H C P) := by
  let J := Drawing.inf H C P
  have jV : J.V = {x} := by rw [show J.V = C.V ∩ P.V from Drawing.inf_V hC hP, inter_comm, touch]
  have jU : J.U = {x} := by
    rw [show J.U = C.U ∩ P.U from Drawing.inf_U hC hP, inter_comm]
    exact path_meets_at_start hP hC path touch
  have hx : x ∈ H.V := hP.1 (path_start_mem path)
  let W : GraphWalk H.toGraph x x := .nil hx
  have wV : (GM11.walkDrawing H W).V = {x} := by
    ext z
    simp [GM11.walkDrawing_V, W, GraphWalk.support]
  have wU : (GM11.walkDrawing H W).U = {x} := by
    ext z
    rw [GM11.mem_walkDrawing_U]
    simp [W, GraphWalk.support, GraphWalk.edges]
  have eq := GM14.Drawing.ext_UV (jU.trans wU.symm) (jV.trans wV.symm)
  have simple : W.IsSimple := by simp [W, GraphWalk.IsSimple, GraphWalk.support]
  change IsDrawingPath J
  rw [eq]
  exact ⟨x, x, GM11.walkDrawing_isPathBetween H simple⟩

/-- Trim the rerouted rails to two retained rings. The paths have exactly
one foot on each boundary, stay in the closed band, and keep a literal
path as their intersection with every retained intermediate ring. -/
theorem receiver_trim_labelled_band_rails
    (surface : IsClosedSurface S) (sphere : IsSphere S)
    {G : SimpleGraph V} (F : SurfaceGraphDrawing S G) {p q : ℕ}
    (A : Fin p → Set S) (R : Fin p → Drawing S)
    (disc : ∀ j, IsClosedDisc (A j)) (strict : ∀ j k, j < k → A j ⊆ interior (A k))
    (rSub : ∀ j, (R j).IsSubdrawing F.drawing) (rim : ∀ j, frontier (A j) = (R j).U)
    (u : Fin p → V) (C : ∀ j, G.Walk (u j) (u j))
    (rTrace : ∀ j, R j = GM11.walkDrawing F.drawing (F.walk (C j)))
    {lo hi : Fin p} (separated : lo < hi) (P : Fin q → Drawing S)
    (a b : Fin q → S) (pSub : ∀ i, (P i).IsSubdrawing F.drawing)
    (pPath : ∀ i, (P i).IsPathBetween (a i) (b i))
    (apart : Pairwise fun i j => Disjoint (P i).V (P j).V)
    (starts : ∀ i, a i ∈ interior (A lo)) (finishes : ∀ i, b i ∉ A hi)
    (contacts : ∀ i j, IsDrawingPath (Drawing.inf F.drawing (R j) (P i))) :
    ∃ v w : Fin q ↪ V, ∃ W : ∀ i, G.Walk (v i) (w i),
      (∀ i, (W i).IsPath ∧ v i ∈ (C lo).support ∧ w i ∈ (C hi).support ∧
        (GM11.walkDrawing F.drawing (F.walk (W i))).U ⊆ A hi \ interior (A lo) ∧
        (GM11.walkDrawing F.drawing (F.walk (W i))).IsSubdrawing (P i)) ∧
      (Pairwise fun i j => Disjoint (walkVertices (W i)) (walkVertices (W j))) ∧
      ∀ i j, lo ≤ j → j ≤ hi → ∃ x y, ∃ J : G.Walk x y,
        J.IsPath ∧ J.toSubgraph = (C j).toSubgraph ⊓ (W i).toSubgraph := by
  classical
  choose x xL y yR Q hSub hPath lTouch rTouch band retained using fun i =>
    receiver_trim_drawn_band surface sphere (rSub lo) (rSub hi) (pSub i)
      (disc lo) (disc hi) (strict lo hi separated) (rim lo) (rim hi)
      (pPath i) (starts i) (finishes i) (contacts i lo) (contacts i hi)
  have qSub (i : Fin q) := (hSub i).trans (pSub i)
  let left (i : Fin q) := F.vertex.symm ⟨x i, (rSub lo).1 (xL i)⟩
  let right (i : Fin q) := F.vertex.symm ⟨y i, (rSub hi).1 (yR i)⟩
  have vPos (i : Fin q) : F.vertexPoint (left i) = x i :=
    congrArg Subtype.val (F.vertex.apply_symm_apply _)
  have wPos (i : Fin q) : F.vertexPoint (right i) = y i :=
    congrArg Subtype.val (F.vertex.apply_symm_apply _)
  have qPath (i : Fin q) : (Q i).IsPathBetween (F.vertexPoint (left i)) (F.vertexPoint (right i)) := by
    rw [vPos, wPos]
    exact hPath i
  choose W simple qV qE using fun i => F.path_of_subdrawing_with_edges (qSub i) (qPath i)
  have qTrace (i : Fin q) : Q i = GM11.walkDrawing F.drawing (F.walk (W i)) := by
    apply Drawing.ext_of_V_E
    · rw [qV, GM11.walkDrawing_V, F.walk_support]
      ext z
      exact List.mem_map.symm
    · rw [qE, GM11.walkDrawing_E, F.walk_edges]
      ext z
      exact List.mem_map.symm
  have cV (j : Fin p) : (R j).V = F.vertexPoint '' walkVertices (C j) := by
    rw [rTrace, GM11.walkDrawing_V, F.walk_support]
    ext z
    exact List.mem_map
  have cE (j : Fin p) : (R j).E = F.edgePoint '' {e | e ∈ (C j).edges} := by
    rw [rTrace, GM11.walkDrawing_E, F.walk_edges]
    ext z
    exact List.mem_map
  have leftMem (i : Fin q) : left i ∈ (C lo).support := by
    have hit : x i ∈ F.vertexPoint '' walkVertices (C lo) := cV lo ▸ xL i
    obtain ⟨z, hz, eq⟩ := hit
    exact F.vertexPoint_injective (eq.trans (vPos i).symm) ▸ hz
  have rightMem (i : Fin q) : right i ∈ (C hi).support := by
    have hit : y i ∈ F.vertexPoint '' walkVertices (C hi) := cV hi ▸ yR i
    obtain ⟨z, hz, eq⟩ := hit
    exact F.vertexPoint_injective (eq.trans (wPos i).symm) ▸ hz
  have dis : Pairwise fun i j => Disjoint (walkVertices (W i)) (walkVertices (W j)) := by
    intro i j ne
    apply (Set.disjoint_image_iff F.vertexPoint_injective).1
    rw [← qV, ← qV]
    exact (apart ne).mono (hSub i).1 (hSub j).1
  let v : Fin q ↪ V := ⟨left, fun i j eq => by
    by_contra ne
    exact disjoint_left.1 (dis ne) (W i).start_mem_support (eq.symm ▸ (W j).start_mem_support)⟩
  let w : Fin q ↪ V := ⟨right, fun i j eq => by
    by_contra ne
    exact disjoint_left.1 (dis ne) (W i).end_mem_support (eq.symm ▸ (W j).end_mem_support)⟩
  refine ⟨v, w, W, fun i => ⟨simple i, leftMem i, rightMem i, qTrace i ▸ band i, qTrace i ▸ hSub i⟩, dis, ?_⟩
  intro i j loJ jHi
  apply F.exact_path_of_drawn_intersection (rSub j) (qSub i) (C j) (W i) (cV j) (cE j) (qV i) (qE i)
  rcases loJ.lt_or_eq with lt₀ | loEq
  · rcases jHi.lt_or_eq with lt₁ | hiEq
    · have inBand : (R j).U ⊆ interior (A hi) \ A lo := by
        intro z hz
        have front : z ∈ frontier (A j) := (rim j).symm ▸ hz
        exact ⟨strict j hi lt₁ ((disc j).isClosed.frontier_subset front), fun h => front.2 (strict lo j lt₀ h)⟩
      rw [Drawing.inf_comm (rSub j) (qSub i), retained i (R j) (rSub j) inBand,
        Drawing.inf_comm (pSub i) (rSub j)]
      exact contacts i j
    · subst j
      exact singleton_contact_is_path (qSub i) (rSub hi) (Drawing.IsPathBetween.symm (hPath i)) (rTouch i)
  · subst j
    exact singleton_contact_is_path (qSub i) (rSub lo) (hPath i) (lTouch i)

end Paper2.HighTangle
