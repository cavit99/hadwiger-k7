module

public import Paper2.ExtTW2022.NooseExterior
public import Paper2.ExtTW2022.AnnularGrid
public import Paper2.ExtTW2022.ShallowGridRouting
public import GraphMinor.GM09.Lawns
import GraphMinor.Compute.Bridge13
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section11b
import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM14.Section8
import GraphMinor.GM14.Section7b

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

/-- Regard the finite rendition graph and its rim as a Graph Minors IX society. -/
@[expose] def renditionSociety {V : Type} [Finite V] (G : SimpleGraph V) (Ω : CyclicPerm V) :
    Society V (Sym2 V) :=
  ⟨Graph.ofSimpleGraph G, Ω, Set.toFinite _, Set.toFinite _, subset_univ _⟩

/-- A clean annular presentation of the exterior of a cylindrical rendition,
with the original graph separation and the images of its drawn subgraphs. -/
structure PresentedCylindricalExterior {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (R : TWCylindricalRendition (S := S) G Ω) where
  core : Society V (Sym2 V)
  annulus : Neighborhood V (Sym2 V)
  presentation : Presentation annulus
  drawing : GraphDrawing annulus.G S
  composition : (renditionSociety G Ω).IsComposition core annulus
  clean : IsCleanPresentation presentation
  coreVertices : core.G.vertexSet = R.rendition.dec.discVertices R.vortex
  exteriorVertices : annulus.G.vertexSet = (R.rendition.dec.discVertices (discInt R.vortex))ᶜ
  innerRim : annulus.Ω₀.bar = R.rendition.dec.boundary R.vortex
  coreEdge : ∀ e ∈ core.G.edgeSet, ∃ f : G.edgeSet, f.val = e ∧
    ((R.rendition.dec.drawing.line f \ range R.point) ∩ R.vortex).Nonempty
  drawingVertex : ∀ v : annulus.G.vertexSet, (drawing.iso.vertexEquiv v).val = R.point v.val
  drawingEdge : ∀ (e : annulus.G.edgeSet) (f : G.edgeSet), f.val = e.val →
    closure (drawing.iso.edgeEquiv e).val = R.rendition.dec.drawing.line f
  coordinates : S → EuclideanPlane
  continuous_coordinates : Continuous coordinates
  injectiveOn_coordinates : InjOn coordinates R.rendition.disk
  outerDisc : presentation.Δ = coordinates '' R.rendition.disk
  innerDisc : presentation.Δ₀ = coordinates '' R.vortex
  discImage : ∀ D ⊆ R.rendition.disk, IsClosedDisc D →
    IsClosedDisc (coordinates '' D) ∧ subBd (coordinates '' D) = coordinates '' discBd D
  subgraphImage : ∀ J, graphDrawingSubgraphU presentation.Γ J =
    coordinates '' graphDrawingSubgraphU drawing J

private theorem graphDrawingSubgraphU_full {S V E : Type} [TopologicalSpace S] [T2Space S]
    {B : Graph V E} (Y : GraphDrawing B S) : graphDrawingSubgraphU Y B = Y.drawing.U := by
  refine subset_antisymm (graphDrawingSubgraphU_subset_drawing_U Y B) ?_
  intro x hx
  rw [Drawing.U_eq] at hx
  rcases hx with hx | hx
  · obtain ⟨v, hv⟩ := Y.iso.vertexEquiv.surjective ⟨x, hx⟩
    exact Or.inl (mem_iUnion₂.mpr ⟨v.val, v.property, v.property, congrArg Subtype.val hv⟩)
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨f, hf⟩ := Y.iso.edgeEquiv.surjective ⟨e, he⟩
    refine Or.inr (mem_iUnion₂.mpr ⟨f.val, f.property, ?_⟩)
    rw [graphDrawingEdgeSet_eq Y f.property, congrArg Subtype.val hf]
    exact hxe

/-- Split at the vortex boundary and carry the exterior drawing to the plane.
The orientation of the inner rim is chosen to agree with the outer rim. -/
theorem exists_presented_cylindrical_exterior {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    (hStrict : R.vortex ⊆ discInt R.rendition.disk) : Nonempty (PresentedCylindricalExterior R) := by
  classical
  let : CompactSpace S := hS.1
  let : Nonempty S := ⟨(GM14.IsClosedDisc.nonempty R.rendition.isDisc).some⟩
  let D := R.rendition.dec
  let B₀ := D.boundary R.vortex
  have hV := D.closedDisc _ R.vortex_mem
  have hVE := hStrict.trans (discInt_subset _)
  have hBd : discBd R.vortex ∩ R.support ⊆ range R.point :=
    D.boundary_vertices _ R.vortex_mem
  obtain ⟨A, B, Y, hSep, hA, hB, hEdgeA, hY, hYp, _, hYS, hYe⟩ :=
    exists_noose_separation_with_drawing hS R hClean hV Subset.rfl hBd univ
  have hA' : A.vertexSet = D.discVertices R.vortex := by simpa using hA
  have hB' : B.vertexSet = (D.discVertices (discInt R.vortex))ᶜ := hB.trans (Set.compl_eq_univ_sdiff _).symm
  have hSep' : GM06.IsGraphSeparation (Graph.ofSimpleGraph G) A B := by
    rwa [← Graph.vertexSet_ofSimpleGraph G, Graph.induce_vertexSet] at hSep
  have hBar : Ω.bar ⊆ B.vertexSet := by
    intro v hv
    have hb : v ∈ D.boundary R.rendition.disk := R.rendition.rim ▸ hv
    rw [hB']
    exact fun h => (hStrict h.1).2 hb
  have hBar₀ : B₀ ⊆ B.vertexSet := by
    intro v hv
    rw [hB']
    exact fun h => h.2 hv
  have hAB : B₀ = A.vertexSet ∩ B.vertexSet := by
    rw [hA', hB']
    ext v
    change R.point v ∈ discBd R.vortex ↔ R.point v ∈ R.vortex ∧ R.point v ∉ discInt R.vortex
    exact ⟨fun h => ⟨discBd_subset _ h, fun h' => h'.2 h⟩,
      fun ⟨hv, hn⟩ => Classical.byContradiction fun hb => hn ⟨hv, hb⟩⟩
  obtain ⟨Ψ, hΨ, ho⟩ := GM14.exists_natural_order_injOn hV.isOArc_discBd (Set.toFinite B₀)
    R.point.injective.injOn (fun _ hx => hx)
  obtain ⟨Ψ', _, hΨ', _, hPres⟩ := GM14.exists_presentation_of_drawing
    R.rendition.isDisc hV hVE R.rendition.order ho
  have hΨ'B₀ := hΨ'.trans hΨ
  let N : Neighborhood V (Sym2 V) :=
    ⟨B, Ω, Ψ', Set.toFinite _, Set.toFinite _, hBar, hΨ'B₀.symm ▸ hBar₀⟩
  let T : Society V (Sym2 V) :=
    ⟨A, Ψ', Set.toFinite _, Set.toFinite _, fun v hv =>
      (show v ∈ A.vertexSet ∩ B.vertexSet from hAB ▸ (hΨ'B₀ ▸ hv : v ∈ B₀)).1⟩
  have hComp : (renditionSociety G Ω).IsComposition T N :=
    ⟨⟨hSep', hBar⟩, rfl, rfl, hΨ'B₀.trans hAB⟩
  obtain ⟨P, f, hf, hfi, hPout, hPin, hDisc, hMove⟩ := hPres N Y rfl rfl hY hYp
    (fun v _ => by change v ∈ D.boundary R.rendition.disk ↔ v ∈ Ω.bar; rw [R.rendition.rim])
    (fun v _ => by change v ∈ B₀ ↔ v ∈ Ψ'.bar; rw [hΨ'B₀])
  have hPinDisc : IsClosedDisc P.Δ₀ := hPin.symm ▸ (hDisc R.vortex hVE hV).1
  have hVtx (v : V) (hv : v ∈ B.vertexSet) :
      graphDrawingVertexSet P.Γ v = {f (R.point v)} := by
    let J := (B.induce {v}).restrict (∅ : Set (Sym2 V))
    have hJ {U : Type} [TopologicalSpace U] (Γ : GraphDrawing B U) :
        graphDrawingSubgraphU Γ J = graphDrawingVertexSet Γ v := by
      simp [J, graphDrawingSubgraphU, Graph.edgeSet_restrict]
    rw [← hJ P.Γ, hMove J, hJ Y, graphDrawingVertexSet_eq_singleton Y hv, hYp, image_singleton]
  have hPClean : IsCleanPresentation P := by
    refine ⟨hPinDisc, ?_, (GraphMinor.Compute.isSimpleGraph_ofSimpleGraph G).mono hSep'.2.1⟩
    rintro x ⟨hxP, hxB⟩
    rw [← graphDrawingSubgraphU_full P.Γ, hMove B, graphDrawingSubgraphU_full Y] at hxP
    rw [hPin, (hDisc R.vortex hVE hV).2] at hxB
    obtain ⟨p, hpY, rfl⟩ := hxP
    obtain ⟨q, hq, hqp⟩ := hxB
    have hp : p ∈ discBd R.vortex := hfi (hVE (discBd_subset _ hq)) (hY hpY).1 hqp ▸ hq
    obtain ⟨v, rfl⟩ := hBd ⟨hp, hYS hpY⟩
    have hv : v ∈ B₀ := hp
    rw [show N.Ω₀.bar = B₀ from hΨ'B₀]
    exact mem_iUnion₂.mpr ⟨v, hv, hVtx v (hBar₀ hv) ▸ mem_singleton _⟩
  exact ⟨⟨T, N, P, Y, hComp, hPClean, hA', hB', hΨ'B₀, hEdgeA, hYp, hYe,
    f, hf, hfi, hPout, hPin, hDisc, hMove⟩⟩

private theorem edges_toGraphWalk_eq {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.toGraphWalk.edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.toGraphWalk, GraphWalk.edges, ih]

/-- A grounded graph cycle is the same labelled circuit in the planar
exterior, and its original drawing is its subgraph carrier. -/
theorem PresentedCylindricalExterior.exists_circuit_of_groundedCycle {S V : Type}
    [TopologicalSpace S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (A : PresentedCylindricalExterior R)
    (C : R.GroundedCycle) : ∃ K : Graph V (Sym2 V), IsGraphCircuit A.annulus.G K ∧
      K.vertexSet = C.vertices ∧ K.edgeSet = C.cycle.edgeSet ∧ graphDrawingSubgraphU A.drawing K =
        walkDrawing R.rendition.dec.drawing C.cycle := by
  let D := R.rendition.dec.drawing
  let W := C.cycle.toGraphWalk
  let K := walkSubgraph W
  have hSep := A.composition.1.1
  have hG : A.annulus.G ≤ Graph.ofSimpleGraph G := hSep.2.1
  have hVertex : K.vertexSet = C.vertices := by
    rw [vertexSet_walkSubgraph, C.cycle.support_toGraphWalk]
    rfl
  have hEdge : K.edgeSet = C.cycle.edgeSet := by rw [edgeSet_walkSubgraph, edges_toGraphWalk_eq]; rfl
  have hEdgeMem {e : Sym2 V} : e ∈ K.edgeSet ↔ e ∈ C.cycle.edges := by rw [hEdge]; rfl
  have hVertMem {v : V} : v ∈ K.vertexSet ↔ v ∈ C.cycle.support := by rw [hVertex]; rfl
  have hESub : K.edgeSet ⊆ A.annulus.G.edgeSet := by
    intro e he
    have heG : e ∈ G.edgeSet := C.cycle.edges_subset_edgeSet (hEdgeMem.mp he)
    have he' : e ∈ A.core.G.edgeSet ∪ A.annulus.G.edgeSet := hSep.2.2.2.1.symm ▸ heG
    refine he'.resolve_left ?_
    intro heA
    obtain ⟨f, rfl, p, hp, hpV⟩ := A.coreEdge e heA
    obtain ⟨i, hi⟩ := (C.mem_edges_iff f.val).mp (hEdgeMem.mp he)
    have hNe : C.cell i ≠ R.vortex := by
      intro h
      exact C.cell_small i (h.symm ▸ R.isVortex)
    exact hp.2 (R.rendition.dec.meet_vertices (C.cell_mem i) R.vortex_mem hNe
      ⟨C.path_in_cell i f hi hp.1, hpV⟩)
  have hVSub : K.vertexSet ⊆ A.annulus.G.vertexSet := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil).mp
      (hVertMem.mp hv)
    obtain ⟨a, b, hab⟩ := A.annulus.G.exists_isLink_of_mem_edgeSet (hESub (hEdgeMem.mpr he))
    have heq := ((Graph.ofSimpleGraph_isLink G _ _ _).mp (hab.mono hG)).1
    rcases Sym2.mem_iff.mp (heq ▸ hve) with rfl | rfl
    · exact hab.left_mem
    · exact hab.right_mem
  have hK : K ≤ A.annulus.G := ⟨hVSub, fun _ _ _ h =>
    (hG.isLink_iff (hESub h.edge_mem)).mpr (h.mono (walkSubgraph_le W))⟩
  obtain ⟨U, hUV, hUE⟩ := exists_walk_down_of_le (walkSubgraph_le W) W
    (fun x hx => show x ∈ K.vertexSet from (vertexSet_walkSubgraph W).symm ▸ hx)
    (fun e he => show e ∈ K.edgeSet from (edgeSet_walkSubgraph W).symm ▸ he)
  have hUc : U.IsSimpleClosed := by
    rw [GraphWalk.IsSimpleClosed, hUV, hUE, C.cycle.support_toGraphWalk, edges_toGraphWalk_eq]
    exact ⟨C.isCycle.support_nodup, C.isCycle.isTrail.edges_nodup⟩
  have hUlen : 0 < U.length := by
    change 0 < U.edges.length
    rw [hUE, edges_toGraphWalk_eq, C.cycle.length_edges]
    exact Nat.pos_of_ne_zero fun h => C.isCycle.not_nil (Walk.length_eq_zero_iff.mp h)
  refine ⟨K, ⟨hK, C.start, U, hUc, hUlen, hUV.symm ▸ vertexSet_walkSubgraph W,
    hUE.symm ▸ edgeSet_walkSubgraph W⟩, hVertex, hEdge, ?_⟩
  have hArc (f : G.edgeSet) (hf : f.val ∈ K.edgeSet) :
      closure (graphDrawingEdgeSet A.drawing f.val) = D.line f := by
    rw [graphDrawingEdgeSet_eq A.drawing (hESub hf)]
    exact A.drawingEdge ⟨f.val, hESub hf⟩ f rfl
  ext x
  rw [mem_walkDrawing_iff_mem_edge_arc D C.cycle C.isCycle.not_nil]
  constructor
  · rintro (hx | hx)
    · obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp hx
      rw [graphDrawingVertexSet_eq_singleton A.drawing (hVSub hv), A.drawingVertex] at hx
      obtain rfl := mem_singleton_iff.mp hx
      obtain ⟨e, he, hv⟩ := (C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil).mp
        (hVertMem.mp hv)
      let f : G.edgeSet := ⟨e, C.cycle.edges_subset_edgeSet he⟩
      exact ⟨f, he, (D.line_vertices f v).mpr hv⟩
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
      have he' : e ∈ C.cycle.edges := hEdgeMem.mp he
      let f : G.edgeSet := ⟨e, C.cycle.edges_subset_edgeSet he'⟩
      exact ⟨f, he', hArc f he ▸ hx⟩
  · rintro ⟨e, he, hx⟩
    have he' : e.val ∈ K.edgeSet := hEdgeMem.mpr he
    exact Or.inr (mem_iUnion₂.mpr ⟨e.val, he', (hArc e he').symm ▸ hx⟩)

private theorem realized_disc_between_nooses {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} {n : ℕ} (N : R.Nest n) (i : Fin n)
    {D : Set S} (hD : IsClosedDisc D) (hDE : D ⊆ R.rendition.disk) (hVD : R.vortex ⊆ D)
    (hBd : discBd D = walkDrawing R.rendition.dec.drawing (N.cycle i).cycle) :
    (∀ j < i, N.disk j ⊆ discInt D) ∧ (∀ j > i, D ⊆ discInt (N.disk j)) := by
  let p := (N.cycle i).cycle
  let d := R.rendition.dec.drawing
  have hMan (x : S) := (hS.2.2 x).isManifoldPoint
  have hArc {x : S} (hx : x ∈ discBd D) :
      ∃ e : G.edgeSet, e.val ∈ p.edges ∧ x ∈ d.line e :=
    (mem_walkDrawing_iff_mem_edge_arc d p (N.cycle i).isCycle.not_nil).mp (hBd ▸ hx)
  constructor
  · intro j hj
    have hOff : Disjoint (N.disk j) (discBd D) := by
      refine disjoint_left.mpr ?_
      intro x hxj hx
      obtain ⟨e, he, hx⟩ := hArc hx
      exact disjoint_left.mp ((nest_cycle_edge_between_nooses hS N hj).2 e he) hx hxj
    rcases hD.side hMan (GM14.IsClosedDisc.isPreconnected (N.disk_closed j)) hOff with h | h
    · exact h
    · obtain ⟨x, hx⟩ := (R.rendition.dec.closedDisc _ R.vortex_mem).nonempty_discInt
      exact (disjoint_left.mp h (N.surrounds j hx.1) (hVD hx.1)).elim
  · intro j hj
    have hb : discBd D ⊆ discInt (N.disk j) := by
      intro x hx
      obtain ⟨e, he, hx⟩ := hArc hx
      exact (nest_cycle_edge_between_nooses hS N hj).1 e he hx
    obtain ⟨J, ⟨hJsub, hJ, hJbd, _⟩, _⟩ := disc_oArc (N.disk j) (discBd D) (N.disk_closed j)
      (hb.trans (discInt_subset _)) hD.isOArc_discBd
    obtain ⟨_, _, hUnique⟩ := disc_oArc R.rendition.disk (discBd D) R.rendition.isDisc
      ((discBd_subset _).trans hDE) hD.isOArc_discBd
    have hEq := (hUnique J (hJsub.trans (N.disk_le j)) hJ hJbd).trans (hUnique D hDE hD rfl).symm
    have hDj : D ⊆ N.disk j := hEq ▸ hJsub
    intro x hx
    by_cases hxb : x ∈ discBd D
    · exact hb hxb
    · exact discInt_mono hMan hD hDj ⟨hx, hxb⟩

/-- A subnest with one intervening noose between chosen cycles gives
strictly nested graph circuits in the annular presentation. The first
and last original nooses serve as the two margins. -/
theorem PresentedCylindricalExterior.exists_presented_nest_of_spaced_cycles {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (A : PresentedCylindricalExterior R) (hClean : HasCleanCells R) {n s : ℕ} (N : R.Nest n)
    (pick : Fin s → Fin n) (hFirst : ∀ i, 0 < (pick i).val) (hLast : ∀ i, (pick i).val + 1 < n)
    (hGap : ∀ ⦃i j⦄, i < j → (pick i).val + 2 ≤ (pick j).val) :
    ∃ (C : Fin s → Graph V (Sym2 V)) (K : Fin s → Set EuclideanPlane),
      A.annulus.IsNest A.presentation C ∧ (∀ j, (C j).vertexSet = (N.cycle (pick j)).vertices) ∧
      (∀ j, (C j).edgeSet = (N.cycle (pick j)).cycle.edgeSet) ∧
      (∀ j, IsClosedDisc (K j) ∧ discBd (K j) = graphDrawingSubgraphU A.presentation.Γ (C j)) ∧
      (∀ j, A.presentation.Δ₀ ⊆ interior (K j)) ∧
      (∀ j, Disjoint (C j).vertexSet A.annulus.Ω.bar) ∧
      (∀ i j : Fin s, i < j → K i ⊆ interior (K j)) ∧
      (∀ j, discBd (K j) = A.coordinates '' walkDrawing R.rendition.dec.drawing (N.cycle (pick j)).cycle) ∧
      ∀ j, K j ⊆ A.presentation.Δ := by
  classical
  choose C hC hCV hCE hCU using fun j => A.exists_circuit_of_groundedCycle (N.cycle (pick j))
  choose D hD hDE hDU hDV _ using fun j => exists_disc_of_drawn_grounded_cycle hS hClean
    (N.cycle (pick j)) (N.disk_closed (pick j)) (N.disk_le (pick j)) (N.surrounds (pick j)) (N.trace (pick j))
  have hBand (i : Fin s) := realized_disc_between_nooses hS N (pick i) (hD i) (hDE i) (hDV i) (hDU i)
  have hVIn (i : Fin s) : R.vortex ⊆ discInt (D i) :=
    (N.surrounds ⟨(pick i).val - 1, by have := (pick i).isLt; omega⟩).trans
      ((hBand i).1 _ (by change (pick i).val - 1 < (pick i).val; have := hFirst i; omega))
  have hOut (i : Fin s) : D i ⊆ discInt R.rendition.disk := by
    let j : Fin n := ⟨(pick i).val + 1, hLast i⟩
    exact ((hBand i).2 j (Nat.lt_succ_self _)).trans
      (discInt_mono (fun x => (hS.2.2 x).isManifoldPoint) (N.disk_closed j) (N.disk_le j))
  have hNested (i j : Fin s) (hij : i < j) : D i ⊆ discInt (D j) := by
    let k : Fin n := ⟨(pick i).val + 1, hLast i⟩
    have hk : k < pick j := by
      change (pick i).val + 1 < (pick j).val
      have := hGap hij
      omega
    exact ((hBand i).2 k (Nat.lt_succ_self _)).trans
      ((discInt_subset _).trans ((hBand j).1 k hk))
  have hpick : Function.Injective pick := by
    intro i j he
    have he' := congrArg Fin.val he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hGap h
      omega
    · have := hGap h
      omega
  have hDis : Pairwise fun i j => Disjoint (C i).vertexSet (C j).vertexSet := by
    intro i j hij
    rw [hCV, hCV]
    exact N.disjoint (hpick.ne hij)
  let K (j : Fin s) := A.coordinates '' D j
  have hK (j : Fin s) : IsClosedDisc (K j) := (A.discImage _ (hDE j) (hD j)).1
  have hKbd (j : Fin s) : subBd (K j) = graphDrawingSubgraphU A.presentation.Γ (C j) := by
    rw [A.subgraphImage, hCU, ← hDU]
    exact (A.discImage _ (hDE j) (hD j)).2
  have hKN (j : Fin s) : A.coordinates '' discInt (D j) ⊆ interior (K j) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [interior_eq_discInt_plane (hK j), discInt, ← subBd_eq_discBd_plane (hK j)]
    refine ⟨mem_image_of_mem _ hx.1, ?_⟩
    rw [(A.discImage _ (hDE j) (hD j)).2]
    rintro ⟨y, hy, he⟩
    exact hx.2 (A.injectiveOn_coordinates (hDE j (discBd_subset _ hy)) (hDE j hx.1) he ▸ hy)
  have hKi (j : Fin s) : A.presentation.Δ₀ ⊆ interior (K j) := by
    rw [A.innerDisc]
    exact (image_mono (hVIn j)).trans (hKN j)
  have hKo (j : Fin s) : Disjoint (C j).vertexSet A.annulus.Ω.bar := by
    refine disjoint_left.mpr ?_
    intro v hv hbar
    have hPoint : R.point v ∈ graphDrawingSubgraphU A.drawing (C j) := Or.inl
      (mem_iUnion₂.mpr ⟨v, hv, (hC j).1.vertexSet_mono hv, A.drawingVertex _⟩)
    have hPoint' : R.point v ∈ discBd (D j) := (hDU j).symm ▸ (hCU j ▸ hPoint)
    have hOrder : A.annulus.Ω = Ω := A.composition.2.1
    have hvRim : v ∈ R.rendition.dec.boundary R.rendition.disk :=
      R.rendition.rim ▸ (hOrder ▸ hbar : v ∈ Ω.bar)
    exact (hOut j (discBd_subset _ hPoint')).2 hvRim
  have hKOrd (i j : Fin s) (hij : i < j) : K i ⊆ interior (K j) :=
    (image_mono (hNested i j hij)).trans (hKN j)
  have hKOut (j : Fin s) : K j ⊆ A.presentation.Δ := A.outerDisc.symm ▸ image_mono (hDE j)
  refine ⟨C, K, ⟨hC, hDis, K, fun j => ⟨hK j, hKbd j⟩, ?_, ?_⟩, hCV, hCE,
    fun j => ⟨hK j, (subBd_eq_discBd_plane (hK j)).symm.trans (hKbd j)⟩, hKi, hKo, hKOrd,
    (fun j => by rw [← subBd_eq_discBd_plane (hK j), hKbd, A.subgraphImage, hCU]), hKOut⟩
  · exact fun j => ⟨(hKi j).trans interior_subset, hKOut j⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Subset.rfl
    · exact (hKOrd i j h).trans interior_subset

/-- Retain only the arm and ring vertices, and take the exterior drawing
on them. This keeps the arms and rings and exposes exactly the prescribed
inner portals. -/
theorem exists_annulus_drawing_on_arms_and_rings {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n r s : ℕ} (N : R.Nest n) (pick : Fin s → Fin n) (hPick : ∀ j, 0 < (pick j).val)
    (P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) r)
    (hP : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex) :
    ∃ (B : Graph V (Sym2 V)) (Y : GraphDrawing B S),
      B ≤ Graph.ofSimpleGraph G ∧
      B.vertexSet = (⋃ i, twWalkVertices (P.path i)) ∪ ⋃ j, (N.cycle (pick j)).vertices ∧
      Y.drawing.U ⊆ R.rendition.disk \ discInt R.vortex ∧
      (∀ v : B.vertexSet, (Y.iso.vertexEquiv v).val = R.point v.val) ∧
      Y.drawing.U ∩ R.vortex = R.point '' range P.last ∧
      Y.drawing.U ∩ discBd R.rendition.disk ⊆ Y.drawing.V ∧
      (∀ i, walkDrawing R.rendition.dec.drawing (P.path i) ⊆ Y.drawing.U) ∧
      (∀ j, walkDrawing R.rendition.dec.drawing (N.cycle (pick j)).cycle ⊆ Y.drawing.U) := by
  classical
  let D := R.rendition.dec
  let W : Set V := (⋃ i, twWalkVertices (P.path i)) ∪ ⋃ j, (N.cycle (pick j)).vertices
  have hV := D.closedDisc _ R.vortex_mem
  have hBd : discBd R.vortex ∩ R.support ⊆ range R.point := D.boundary_vertices _ R.vortex_mem
  obtain ⟨A, B, Y, hSep, _, hBW, hAE, hY, hYp, _, hYS, hYe⟩ :=
    exists_noose_separation_with_drawing hS R hClean hV Subset.rfl hBd W
  have hG : B ≤ Graph.ofSimpleGraph G := hSep.2.1.trans ((Graph.ofSimpleGraph G).induce_le (subset_univ _))
  have hRingOff (j : Fin s) (e : G.edgeSet) (he : e.val ∈ (N.cycle (pick j)).cycle.edges) :
      Disjoint (D.drawing.line e) R.vortex := by
    let k : Fin n := ⟨0, Nat.zero_lt_of_lt (pick j).isLt⟩
    exact ((nest_cycle_edge_between_nooses hS N (show k < pick j from hPick j)).2 e he).mono_right
      (N.surrounds k)
  have hW {v : V} (hv : v ∈ W) (hVtx : R.point v ∈ R.vortex) : v ∈ range P.last := by
    rcases hv with hv | hv
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact ⟨i, (Classical.byContradiction fun h => hP i v hi h hVtx).symm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      obtain ⟨e, he, hev⟩ := ((N.cycle (pick j)).cycle.mem_support_iff_exists_mem_edges_of_not_nil
        (N.cycle (pick j)).isCycle.not_nil).mp hj
      let f : G.edgeSet := ⟨e, (N.cycle (pick j)).cycle.edges_subset_edgeSet he⟩
      exact (disjoint_left.mp (hRingOff j f he) ((D.drawing.line_vertices f v).mpr hev) hVtx).elim
  have hWB : B.vertexSet = W := by
    refine hBW.trans (subset_antisymm sdiff_subset ?_)
    intro v hv
    refine ⟨hv, fun h => ?_⟩
    obtain ⟨i, rfl⟩ := hW hv h.1
    exact h.2 (P.last_mem i)
  have hPoint {v : V} (hv : v ∈ W) : R.point v ∈ Y.drawing.V :=
    hYp ⟨v, hWB.symm ▸ hv⟩ ▸ (Y.iso.vertexEquiv ⟨v, hWB.symm ▸ hv⟩).property
  have hSub {a b : V} (p : G.Walk a b) (hVtx : twWalkVertices p ⊆ W)
      (hArc : ∀ e : G.edgeSet, e.val ∈ p.edges →
        Disjoint (D.drawing.line e \ range R.point) R.vortex) : walkDrawing D.drawing p ⊆ Y.drawing.U := by
    intro z hz
    rcases mem_walkDrawing D.drawing p hz with ⟨v, hv, rfl⟩ | ⟨e, he, hz⟩
    · exact Y.drawing.V_subset_U (hPoint (hVtx hv))
    · obtain ⟨⟨x, y⟩, hxy⟩ := e
      let e : G.edgeSet := ⟨s(x, y), hxy⟩
      have hl : (Graph.ofSimpleGraph G).IsLink e.val x y :=
        (Graph.ofSimpleGraph_isLink G _ _ _).mpr ⟨rfl, hxy⟩
      have hx : x ∈ W := hVtx (Walk.mem_support_of_mem_edges he (Sym2.mem_iff.mpr (Or.inl rfl)))
      have hy : y ∈ W := hVtx (Walk.mem_support_of_mem_edges he (Sym2.mem_iff.mpr (Or.inr rfl)))
      have heW : e.val ∈ ((Graph.ofSimpleGraph G).induce W).edgeSet := ⟨x, y, hl, hx, hy⟩
      have heAB : e.val ∈ A.edgeSet ∪ B.edgeSet := hSep.2.2.2.1.symm ▸ heW
      have heB : e.val ∈ B.edgeSet := heAB.resolve_left fun heA => by
        obtain ⟨f, hf, p, hp, hp'⟩ := hAE _ heA
        have hf' : f = e := Subtype.ext hf
        exact disjoint_left.mp (hArc e he) (hf' ▸ hp) hp'
      refine Y.drawing.closure_subset_U (Y.iso.edgeEquiv ⟨e.val, heB⟩).property ?_
      rw [hYe ⟨e.val, heB⟩ e rfl]
      exact hz
  have hSupport {v : V} (hv : R.point v ∈ Y.drawing.U) : v ∈ W := by
    by_cases hVtx : R.point v ∈ Y.drawing.V
    · obtain ⟨w, hw⟩ := Y.iso.vertexEquiv.surjective ⟨R.point v, hVtx⟩
      have heq : w.val = v := R.point.injective ((hYp w).symm.trans (congrArg Subtype.val hw))
      exact heq ▸ (hWB ▸ w.property)
    obtain ⟨e, he, hzE⟩ := Y.drawing.exists_edge_of_mem hv hVtx
    obtain ⟨f, hf⟩ := Y.iso.edgeEquiv.surjective ⟨e, he⟩
    have hfG : f.val ∈ G.edgeSet := hG.edgeSet_mono f.property
    have heq : closure e = D.drawing.line ⟨f.val, hfG⟩ := by
      have heF : (Y.iso.edgeEquiv f).val = e := congrArg Subtype.val hf
      rw [← heF]
      exact hYe f ⟨f.val, hfG⟩ rfl
    have hInc := (D.drawing.line_vertices ⟨f.val, hfG⟩ v).mp (heq ▸ subset_closure hzE)
    obtain ⟨x, y, hxy⟩ := B.exists_isLink_of_mem_edgeSet f.property
    have hfxy := ((Graph.ofSimpleGraph_isLink G _ _ _).mp (hxy.mono hG)).1
    rcases Sym2.mem_iff.mp (hfxy ▸ hInc) with rfl | rfl
    · exact hWB ▸ hxy.left_mem
    · exact hWB ▸ hxy.right_mem
  refine ⟨B, Y, hG, hWB, hY, hYp, ?_, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro z ⟨hzY, hzV⟩
      have hzB : z ∈ discBd R.vortex := Classical.byContradiction fun hn => (hY hzY).2 ⟨hzV, hn⟩
      obtain ⟨v, rfl⟩ := hBd ⟨hzB, hYS hzY⟩
      exact mem_image_of_mem _ (hW (hSupport hzY) hzV)
    · rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨Y.drawing.V_subset_U (hPoint (Or.inl (mem_iUnion.mpr ⟨i, (P.path i).end_mem_support⟩))),
        discBd_subset _ (P.last_mem i)⟩
  · rintro z ⟨hz, hzRim⟩
    obtain ⟨v, _, rfl⟩ := R.rendition.rim_drawing ⟨hzRim, hYS hz⟩
    exact hPoint (hSupport hz)
  · intro i
    apply hSub (P.path i) (fun _ hv => Or.inl (mem_iUnion.mpr ⟨i, hv⟩))
    intro e he
    refine disjoint_left.mpr ?_
    intro z hz hzV
    have heSub := edge_ends_in_disc_of_open_arc_meets hS D.drawing hV hBd e ⟨z, hz, hzV⟩
    obtain ⟨⟨x, y⟩, hxy⟩ := e
    let e : G.edgeSet := ⟨s(x, y), hxy⟩
    have hLine := D.drawing.ends e rfl
    have hx := hP i x (Walk.mem_support_of_mem_edges he (Sym2.mem_iff.mpr (Or.inl rfl)))
    have hy := hP i y (Walk.mem_support_of_mem_edges he (Sym2.mem_iff.mpr (Or.inr rfl)))
    exact (G.mem_edgeSet.mp hxy).ne ((Classical.byContradiction fun hn => hx hn (heSub hLine.left_mem)).trans
      (Classical.byContradiction fun hn => hy hn (heSub hLine.right_mem)).symm)
  · intro j
    exact hSub (N.cycle (pick j)).cycle (fun _ hv => Or.inr (mem_iUnion.mpr ⟨j, hv⟩))
      (fun e he => (hRingOff j e he).mono_left sdiff_subset)

/-- The retained arms and rings have a planar drawing with the original
vertex labels. Its inner boundary contains exactly the arm portals. -/
theorem PresentedCylindricalExterior.exists_planar_drawing_on_arms_and_rings {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (A : PresentedCylindricalExterior R) (hClean : HasCleanCells R)
    {n r s : ℕ} (N : R.Nest n) (pick : Fin s → Fin n) (hPick : ∀ j, 0 < (pick j).val)
    (P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) r)
    (hP : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex) :
    ∃ (B : Graph V (Sym2 V)) (Y : GraphDrawing B EuclideanPlane) (pos : V ↪ EuclideanPlane),
      B ≤ Graph.ofSimpleGraph G ∧
      B.vertexSet = (⋃ i, twWalkVertices (P.path i)) ∪ ⋃ j, (N.cycle (pick j)).vertices ∧
      (∀ v, pos v = A.coordinates (R.point v)) ∧
      (∀ v : B.vertexSet, (Y.iso.vertexEquiv v).val = pos v.val) ∧
      Y.drawing.V ∩ discBd A.presentation.Δ₀ = range (pos ∘ P.last) ∧
      Y.drawing.IsNormal (discBd A.presentation.Δ₀) ∧ Y.drawing.IsNormal (discBd A.presentation.Δ) ∧
      (∀ i, A.coordinates '' walkDrawing R.rendition.dec.drawing (P.path i) ⊆ Y.drawing.U) ∧
      (∀ j, A.coordinates '' walkDrawing R.rendition.dec.drawing (N.cycle (pick j)).cycle ⊆ Y.drawing.U) := by
  let F := R.rendition.disk
  let D := R.rendition.dec
  let f := A.coordinates
  have hF := R.rendition.isDisc
  have hV := D.closedDisc _ R.vortex_mem
  have hVF : R.vortex ⊆ F := R.rendition.cells_le _ R.vortex_mem
  let : Nonempty S := ⟨(GM14.IsClosedDisc.nonempty hF).some⟩
  obtain ⟨B, Y, hG, hBW, hY, hYp, hCap, hRim, hArm, hRing⟩ :=
    exists_annulus_drawing_on_arms_and_rings hS R hClean N pick hPick P hP
  have hYF : Y.drawing.U ⊆ F := hY.trans sdiff_subset
  have hPosF : range R.point ⊆ F := fun _ hp => R.rendition.drawing_le (Or.inl hp)
  let pos : V ↪ EuclideanPlane := ⟨f ∘ R.point, fun _ _ h => R.point.injective
    (A.injectiveOn_coordinates (hPosF (mem_range_self _)) (hPosF (mem_range_self _)) h)⟩
  obtain ⟨Y', hYU, hYV, hY'p, _, _, _⟩ := GM09.GraphDrawing.transportOn Y
    (hF.isCompact.of_isClosed_subset Y.drawing.isClosed_U hYF)
    (A.continuous_coordinates.continuousOn) (A.injectiveOn_coordinates.mono hYF)
  have hb {E : Set S} (hEF : E ⊆ F) (hE : IsClosedDisc E) :
      discBd (f '' E) = f '' discBd E :=
    (subBd_eq_discBd_plane (A.discImage _ hEF hE).1).symm.trans (A.discImage _ hEF hE).2
  have hNorm {E : Set S} (hEF : E ⊆ F) (hE : IsClosedDisc E)
      (h : Y.drawing.U ∩ discBd E ⊆ Y.drawing.V) : Y'.drawing.IsNormal (discBd (f '' E)) := by
    rw [Drawing.IsNormal, inter_comm, hYU, hb hEF hE, hYV,
      ← A.injectiveOn_coordinates.image_inter hYF ((discBd_subset _).trans hEF)]
    exact image_mono h
  have hCapBd : Y.drawing.V ∩ discBd R.vortex = R.point '' range P.last := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, hzB⟩
      exact hCap ▸ ⟨Y.drawing.V_subset_U hz, discBd_subset _ hzB⟩
    · rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
      have hm : P.last i ∈ B.vertexSet := hBW.symm ▸ Or.inl (mem_iUnion.mpr
        ⟨i, (P.path i).end_mem_support⟩)
      exact ⟨hYp ⟨P.last i, hm⟩ ▸ (Y.iso.vertexEquiv ⟨P.last i, hm⟩).property, P.last_mem i⟩
  have hCapNorm : Y.drawing.U ∩ discBd R.vortex ⊆ Y.drawing.V := fun z hz =>
    (hCapBd.symm ▸ (hCap ▸ ⟨hz.1, discBd_subset _ hz.2⟩ : z ∈ R.point '' range P.last) :
      z ∈ Y.drawing.V ∩ discBd R.vortex).1
  refine ⟨B, Y', pos, hG, hBW, fun _ => rfl,
    fun v => (hY'p v).trans (congrArg f (hYp v)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [A.innerDisc, hb hVF hV, hYV, ← A.injectiveOn_coordinates.image_inter
      (Y.drawing.V_subset_U.trans hYF) ((discBd_subset _).trans hVF), hCapBd, image_image]
    exact (Set.range_comp pos P.last).symm
  · rw [A.innerDisc]
    exact hNorm hVF hV hCapNorm
  · rw [A.outerDisc]
    exact hNorm Subset.rfl hF hRim
  · intro i
    rw [hYU]
    exact image_mono (hArm i)
  · intro j
    rw [hYU]
    exact image_mono (hRing j)

/-- Uncross the retained arms and rings into a plane annular grid. Every
column begins at its assigned original portal, and every row and column
is drawn on the graph induced by the original arms and rings. -/
theorem PresentedCylindricalExterior.exists_planar_annular_grid {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (A : PresentedCylindricalExterior R) (hClean : HasCleanCells R)
    {n r s : ℕ} (N : R.Nest n) (hn : 2 ≤ n) (pick : Fin s → Fin n)
    (hFirst : ∀ i, 0 < (pick i).val) (hLast : ∀ i, (pick i).val + 1 < n)
    (hGap : ∀ ⦃i j⦄, i < j → (pick i).val + 2 ≤ (pick j).val)
    (P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) r)
    (hP : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex) :
    ∃ (B : Graph V (Sym2 V)) (Y : GraphDrawing B EuclideanPlane) (pos : V ↪ EuclideanPlane)
      (Q : Fin r → Drawing EuclideanPlane) (v : Fin r → EuclideanPlane)
      (T : Fin s → Drawing EuclideanPlane) (E : Fin s → Set EuclideanPlane),
      B ≤ Graph.ofSimpleGraph G ∧
      B.vertexSet = (⋃ i, twWalkVertices (P.path i)) ∪ ⋃ j, (N.cycle (pick j)).vertices ∧
      (∀ x, pos x = A.coordinates (R.point x)) ∧
      (∀ x : B.vertexSet, (Y.iso.vertexEquiv x).val = pos x.val) ∧
      Y.drawing.V ∩ discBd A.presentation.Δ₀ = range (pos ∘ P.last) ∧
      Y.drawing.IsNormal (discBd A.presentation.Δ₀) ∧
      (∀ i, (Q i).IsSubdrawing Y.drawing ∧ v i ∈ discBd A.presentation.Δ ∧
        (Q i).IsPathBetween (pos (P.last i)) (v i) ∧ (Q i).U ⊆ A.presentation.Δ \ discInt A.presentation.Δ₀) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      (∀ j, (T j).IsSubdrawing Y.drawing ∧ (T j).IsCircuit ∧ IsClosedDisc (E j) ∧
        discBd (E j) = (T j).U ∧ A.presentation.Δ₀ ⊆ E j ∧ E j ⊆ A.presentation.Δ) ∧
      Monotone E ∧ (Pairwise fun i j => Disjoint (T i).V (T j).V) ∧
      ∀ i j, ∃ (K : Drawing EuclideanPlane) (x y : EuclideanPlane), K.IsSubdrawing Y.drawing ∧
        K.U = (Q i).U ∩ (T j).U ∧ K.V = (Q i).V ∩ (T j).V ∧ K.IsPathBetween x y := by
  obtain ⟨B, Y, pos, hB, hBV, hPos, hYpos, hCap, hNormalI, hNormalO, hAY, hRY⟩ :=
    A.exists_planar_drawing_on_arms_and_rings hS hClean N pick hFirst P hP
  obtain ⟨_, D, _, _, _, hD, hDI, _, hDD, hDgeom, hDO⟩ :=
    A.exists_presented_nest_of_spaced_cycles hS hClean N pick hFirst hLast hGap
  have hI := A.clean.disc₀
  have hO := A.presentation.isClosedDisc_Δ
  have hF := R.rendition.isDisc
  let f := A.coordinates
  have hVF : R.vortex ⊆ R.rendition.disk := R.rendition.cells_le _ R.vortex_mem
  have hFb : discBd A.presentation.Δ = f '' discBd R.rendition.disk := by
    rw [A.outerDisc, ← subBd_eq_discBd_plane (A.discImage _ Subset.rfl hF).1]
    exact (A.discImage _ Subset.rfl hF).2
  have hStrict := vortex_strictly_inside_of_two_cycles hS N hn
  have hIn : A.presentation.Δ₀ ⊆ discInt A.presentation.Δ := by
    rw [A.innerDisc]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨A.outerDisc.symm ▸ mem_image_of_mem f (hVF hz), ?_⟩
    rw [hFb]
    rintro ⟨w, hw, hwz⟩
    exact (hStrict hz).2 (A.injectiveOn_coordinates (discBd_subset _ hw) (hVF hz) hwz ▸ hw)
  have hBd := R.rendition.dec.boundary_vertices _ R.vortex_mem
  obtain ⟨C, hC, hCDis, hCeq⟩ := exists_clean_exterior_arms hS R hClean
    (R.rendition.dec.closedDisc _ R.vortex_mem) Subset.rfl hBd P hP
  let C' (i : Fin r) := f '' C i
  have hCY (i : Fin r) : C' i ⊆ Y.drawing.U := by
    change f '' C i ⊆ Y.drawing.U
    rw [hCeq i]
    exact hAY i
  have hCCon (i : Fin r) : IsPreconnected (C' i) :=
    (hC i).2.1.isPreconnected.image f A.continuous_coordinates.continuousOn
  have hCDis' : Pairwise fun i j => Disjoint (C' i) (C' j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.mp (hCDis hij) hx
      (A.injectiveOn_coordinates ((hC j).2.2.1 hy) ((hC i).2.2.1 hx) he ▸ hy)
  have hCI (i : Fin r) : (C' i ∩ A.presentation.Δ₀).Nonempty := by
    refine ⟨pos (P.last i), ?_, ?_⟩
    · rw [hPos]
      exact mem_image_of_mem _ (hC i).2.2.2.2.1
    · rw [A.innerDisc, hPos]
      exact mem_image_of_mem _ (discBd_subset _ (P.last_mem i))
  have hCO (i : Fin r) : (C' i ∩ discBd A.presentation.Δ).Nonempty := by
    rw [hFb]
    have hRim : P.first i ∈ R.rendition.dec.boundary R.rendition.disk := R.rendition.rim ▸ P.first_mem i
    exact ⟨f (R.point (P.first i)), mem_image_of_mem _ (hC i).2.2.2.1,
      mem_image_of_mem _ hRim⟩
  have hDY (j : Fin s) : discBd (D j) ⊆ Y.drawing.U := hDgeom j ▸ hRY j
  have hDDis : Pairwise fun i j => Disjoint (discBd (D i)) (discBd (D j)) := by
    intro i j hij
    have hSep (a b : Fin s) (hab : a < b) : Disjoint (discBd (D a)) (discBd (D b)) := by
      refine disjoint_left.mpr fun z hza hzb => ?_
      have hz := hDD a b hab (discBd_subset _ hza)
      rw [interior_eq_discInt_plane (hD b).1] at hz
      exact hz.2 hzb
    rcases lt_or_gt_of_ne hij with h | h
    · exact hSep i j h
    · exact (hSep j i h).symm
  let port : Fin r ↪ EuclideanPlane := ⟨pos ∘ P.last, fun i j hij => by
    by_contra hne
    have hij' : P.last i = P.last j := pos.injective hij
    have hj : P.last i ∈ twWalkVertices (P.path j) := by
      change P.last i ∈ (P.path j).support
      rw [hij']
      exact (P.path j).end_mem_support
    exact Set.disjoint_left.mp (P.disjoint hne) (P.path i).end_mem_support hj⟩
  obtain ⟨Q, v, T, E, hQ, hQDis, hT, hE, hTDis, hMeet⟩ :=
    exists_plane_annular_grid_at_prescribed_portals Y.drawing hI hO hIn hNormalI hNormalO port hCap
      C' hCY hCCon hCDis' hCI hCO D (fun j => (hD j).1) (fun j => (hDI j).trans interior_subset)
      hDO hDY hDDis
  exact ⟨B, Y, pos, Q, v, T, E, hB, hBV, hPos, hYpos, hCap, hNormalI, hQ, hQDis, hT, hE, hTDis, hMeet⟩

private theorem drawing_labels {V : Type} {G : SimpleGraph V} {B : Graph V (Sym2 V)}
    (hB : B ≤ Graph.ofSimpleGraph G) (Y : GraphDrawing B EuclideanPlane) (pos : V ↪ EuclideanPlane)
    (hpos : ∀ x : B.vertexSet, (Y.iso.vertexEquiv x).val = pos x.val) :
    (∀ z ∈ Y.drawing.V, ∃ x ∈ B.vertexSet, pos x = z) ∧
    ∀ e x y, Y.drawing.toGraph.IsLink e (pos x) (pos y) → G.Adj x y := by
  have hV : ∀ z ∈ Y.drawing.V, ∃ x ∈ B.vertexSet, pos x = z := by
    intro z hz
    obtain ⟨x, hx⟩ := Y.iso.vertexEquiv.surjective ⟨z, hz⟩
    exact ⟨x, x.property, (hpos x).symm.trans (congrArg Subtype.val hx)⟩
  refine ⟨hV, ?_⟩
  intro e x y h
  obtain ⟨a, ha, he⟩ := hV _ h.left_mem
  obtain ⟨b, hb, hf⟩ := hV _ h.right_mem
  have hX := pos.injective he
  have hY := pos.injective hf
  subst a b
  obtain ⟨f, hf⟩ := Y.iso.edgeEquiv.surjective ⟨e, h.edge_mem⟩
  have h' : Y.drawing.toGraph.IsLink (Y.iso.edgeEquiv f).val
      (Y.iso.vertexEquiv ⟨x, ha⟩).val (Y.iso.vertexEquiv ⟨y, hb⟩).val := by
    rw [hf, hpos, hpos]
    exact h
  obtain ⟨he, hmem⟩ := (Graph.ofSimpleGraph_isLink G _ _ _).mp (((Y.iso.isLink_iff f _ _).mpr h').mono hB)
  exact G.mem_edgeSet.mp (he ▸ hmem)

private theorem swap_left_pairs_cross_on {S : Type} [TopologicalSpace S] {F : Set S}
    {a c b d : S} (h : PairsCrossOn F a c b d) : PairsCrossOn F c a b d := by
  obtain ⟨ha, hb, hc, hd, hac, hbd, hab, had, hcb, hcd, h⟩ := h
  exact ⟨hc, hb, ha, hd, hac.symm, hbd, hcb, hcd, hab, had, by rwa [pair_comm c a]⟩

set_option maxHeartbeats 1500000 in
/-- The uncrossed annular grid has a labelled cylinder model rooted at
the prescribed portals. Every bag uses only an original arm or ring
vertex. The innermost uncrossed row is reserved to separate the chosen
rows from the inner boundary. -/
theorem PresentedCylindricalExterior.exists_rooted_shallowVortexCylinder_on_arms_and_rings {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (A : PresentedCylindricalExterior R) (hClean : HasCleanCells R)
    {n t : ℕ} (N : R.Nest n) (hn : 2 ≤ n) (ht : 0 < t) (pick : Fin (t + 1) → Fin n)
    (hFirst : ∀ i, 0 < (pick i).val) (hLast : ∀ i, (pick i).val + 1 < n)
    (hGap : ∀ ⦃i j⦄, i < j → (pick i).val + 2 ≤ (pick j).val)
    (P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (4 * t))
    (hP : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex)
    (hOrder : ∀ i j k l : Fin (4 * t), (i.val + 1) % (4 * t) = j.val →
      ¬ PairsCrossOn (discBd A.presentation.Δ₀) (A.coordinates (R.point (P.last i)))
        (A.coordinates (R.point (P.last j))) (A.coordinates (R.point (P.last k)))
        (A.coordinates (R.point (P.last l)))) :
    ∃ B : MinorModel (shallowVortexCylinder t) G,
      (∀ i, P.last i ∈ B.bag (⟨0, ht⟩, i)) ∧
      ∀ u, B.bag u ⊆ (⋃ i, twWalkVertices (P.path i)) ∪ ⋃ j, (N.cycle (pick j)).vertices := by
  classical
  obtain ⟨B, Y, pos, Q, w, T, E, hB, hBV, hPos, hYpos, hCap, hNormal, hQ, hQDis, hT, hE, hTDis, hMeet⟩ :=
    A.exists_planar_annular_grid hS hClean N hn pick hFirst hLast hGap P hP
  let Γ := Y.drawing
  let I := A.presentation.Δ₀
  let port : Fin (4 * t) ↪ EuclideanPlane := ⟨pos ∘ P.last, by
    intro i j he
    by_contra hne
    have he' : P.last i = P.last j := pos.injective he
    have hm : P.last i ∈ twWalkVertices (P.path j) := by rw [he']; exact (P.path j).end_mem_support
    exact Set.disjoint_left.mp (P.disjoint hne) (P.path i).end_mem_support hm⟩
  have hQDisU : Pairwise fun i j => Disjoint (Q i).U (Q j).U := fun i j hij =>
    GM14.disjoint_U_of_disjoint_V (hQ i).1 (hQ j).1 (hQDis hij)
  have hTDisU : Pairwise fun i j => Disjoint (T i).U (T j).U := fun i j hij =>
    GM14.disjoint_U_of_disjoint_V (hT i).1 (hT j).1 (hTDis hij)
  have hDisc (j : Fin (t + 1)) := (hT j).2.2.1
  have hDiscBd (j : Fin (t + 1)) := (hT j).2.2.2.1
  have hDiscOff (i j : Fin (t + 1)) (hij : i ≠ j) : Disjoint (discBd (E i)) (discBd (E j)) := by
    rw [hDiscBd, hDiscBd]
    exact hTDisU hij
  have hDiscStrict {i j : Fin (t + 1)} (hij : i < j) : E i ⊆ discInt (E j) := by
    intro z hz
    by_cases hb : z ∈ discBd (E i)
    · exact ⟨hE hij.le hz, fun h => Set.disjoint_left.mp (hDiscOff i j hij.ne) hb h⟩
    · exact discInt_mono isManifoldPoint_plane (hDisc i) (hE hij.le) ⟨hz, hb⟩
  let row (j : Fin t) := T j.succ
  let ring (j : Fin t) := E j.succ
  have hIring (j : Fin t) : I ⊆ discInt (ring j) :=
    ((hT 0).2.2.2.2.1).trans (hDiscStrict (show (0 : Fin (t + 1)) < j.succ from Nat.succ_pos _))
  have hHit (i : Fin (4 * t)) (j : Fin t) : ((Q i).V ∩ (row j).V).Nonempty := by
    obtain ⟨K, x, y, _, _, hKV, W, _, hW, _⟩ := hMeet i j.succ
    exact ⟨x, hKV ▸ hW.symm ▸ W.start_mem_support⟩
  have hContact (i : Fin (4 * t)) (j : Fin t) : IsPreconnected ((Q i).U ∩ (row j).U) := by
    obtain ⟨K, x, y, _, hKU, _, hKP⟩ := hMeet i j.succ
    exact hKU ▸ GM09.PlanarNests.Drawing.IsPathBetween.isPreconnected_U hKP
  have hRail (i : Fin (4 * t)) : (Q i).IsSubdrawing Γ ∧ (Q i).IsPathBetween (port i) (w i) ∧
      Disjoint (Q i).U (discInt I) :=
    ⟨(hQ i).1, (hQ i).2.2.1, Set.disjoint_left.mpr fun _ hx hd => ((hQ i).2.2.2 hx).2 hd⟩
  choose m hm hCross using fun j : Fin t =>
    exists_ordered_first_row_contacts isManifoldPoint_plane (hT j.succ).1 A.clean.disc₀ (hDisc j.succ)
      (hIring j) (hDiscBd j.succ) hNormal port hCap Q w hRail hQDis (fun i => hHit i j)
  obtain ⟨hV, hAdj⟩ := drawing_labels hB Y pos hYpos
  have hRange : Γ.V ⊆ range pos := fun z hz => by obtain ⟨x, _, hx⟩ := hV z hz; exact ⟨x, hx⟩
  have hwV (i : Fin (4 * t)) : w i ∈ Γ.V := by
    obtain ⟨W, _, hv, _⟩ := (hRail i).2.1
    exact (hRail i).1.1 (hv.symm ▸ W.end_mem_support)
  choose b _ hb using fun i => hV _ (hwV i)
  have hPath (i : Fin (4 * t)) : (Q i).IsPathBetween (pos (P.last i)) (pos (b i)) :=
    (hb i).symm ▸ (hRail i).2.1
  choose L W hL hW hLW hWU hLV using fun i =>
    exists_labelled_walk_of_path_subdrawing pos hRange hAdj (hRail i).1 (hPath i)
  have hLDis : Pairwise fun i j => Disjoint (twWalkVertices (L i)) (twWalkVertices (L j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hz h'z => Set.disjoint_left.mp (hQDis hij)
      (hLV i ▸ mem_image_of_mem pos hz) (hLV j ▸ mem_image_of_mem pos h'z)
  have hKeep {z : V} (hz : pos z ∈ Γ.V) : z ∈ B.vertexSet := by
    obtain ⟨x, hx, he⟩ := hV _ hz
    exact pos.injective he ▸ hx
  have hLU (i : Fin (4 * t)) : twWalkVertices (L i) ⊆ B.vertexSet := fun z hz =>
    hKeep ((hRail i).1.1 (hLV i ▸ mem_image_of_mem pos hz))
  let C (u : Fin t × Fin (4 * t)) : Set ℕ :=
    {k | k ≤ (L u.2).length ∧ pos ((L u.2).getVert k) ∈ (row u.1).V}
  have hC (u : Fin t × Fin (4 * t)) : (C u).Nonempty := by
    obtain ⟨z, hzQ, hzT⟩ := hHit u.2 u.1
    obtain ⟨x, hx, rfl⟩ := hLV u.2 ▸ hzQ
    obtain ⟨k, hkx, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    subst x
    exact ⟨k, hk, hzT⟩
  have hCFin (u : Fin t × Fin (4 * t)) : (C u).Finite := (finite_Iic _).subset (fun _ h => h.1)
  choose low hLow hLowMin using fun u => (C u).exists_min_image id (hCFin u) (hC u)
  choose hi hHi hHiMax using fun u => (C u).exists_max_image id (hCFin u) (hC u)
  let lo (u : Fin t × Fin (4 * t)) := if u.1.val = 0 then 0 else low u
  have hLowLe (u : Fin t × Fin (4 * t)) : lo u ≤ low u := by
    dsimp [lo]
    split <;> omega
  have hInterval (u : Fin t × Fin (4 * t)) : lo u ≤ hi u ∧ hi u ≤ (L u.2).length :=
    ⟨(hLowLe u).trans (hLowMin u _ (hHi u)), (hHi u).1⟩
  have hWL (i : Fin (4 * t)) : (W i).support.length = (L i).length + 1 := by
    rw [← hLW, List.length_map, Walk.length_support]
  have hIdx (i : Fin (4 * t)) (k : ℕ) (hk : k ≤ (L i).length) :
      (W i).support[k]'(by rw [hWL]; omega) = pos ((L i).getVert k) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← hLW, List.getElem?_map, ← (L i).getVert_eq_support_getElem? hk]
    rfl
  have hRowOrder {j k : Fin t} (hjk : j < k) (i : Fin (4 * t)) : hi (j, i) < lo (k, i) := by
    have hKin : k.val ≠ 0 := by omega
    rw [show lo (k, i) = low (k, i) from ite_eq_right hKin]
    let g (p : Fin t × Fin (4 * t)) (k : ℕ) (hk : k ∈ C p) : Fin (W p.2).support.length :=
      ⟨k, by rw [hWL]; exact Nat.lt_succ_of_le hk.1⟩
    have hJ : (W i).support[(g (j, i) (hi (j, i)) (hHi (j, i))).val] ∈ discBd (ring j) := by
      rw [hIdx i _ (hHi (j, i)).1, hDiscBd j.succ]
      exact (row j).V_subset_U (hHi (j, i)).2
    have hK : (W i).support[(g (k, i) (low (k, i)) (hLow (k, i))).val] ∈ discBd (ring k) := by
      rw [hIdx i _ (hLow (k, i)).1, hDiscBd k.succ]
      exact (row k).V_subset_U (hLow (k, i)).2
    have hOn : IsPreconnected ((GM11.walkDrawing Γ (W i)).U ∩ discBd (ring j)) := by
      rw [hWU, hDiscBd j.succ]
      exact hContact i j
    have hStart : pos (P.last i) ∈ ring j := (hIring j (discBd_subset _
      (show port i ∈ discBd I from (hCap.symm ▸ mem_range_self i : port i ∈ Γ.V ∩ discBd I).2))).1
    exact column_contacts_ordered_by_nested_discs isManifoldPoint_plane (W i) (hW i) (hDisc j.succ)
      (hE (Fin.succ_le_succ_iff.mpr hjk.le)) (hDiscOff _ _ ((Fin.succ_injective _).ne hjk.ne)) hStart hOn hJ hK
  let H := shallowVortexCylinder t
  have hH : H ≤ shallowVortexGrid t := by
    intro u v h
    change u ≠ v ∧ (_ ∨ _) at h
    rcases h with ⟨hn, h | h⟩
    · exact ⟨hn, Or.inl (h.elim (fun hv => Or.inl hv) (fun hc => Or.inr (Or.inl hc)))⟩
    · exact ⟨hn, Or.inr (h.elim (fun hv => Or.inl hv) (fun hc => Or.inr (Or.inl hc)))⟩
  have hHor {u v : Fin t × Fin (4 * t)} (hEq : u.1 = v.1) (he : H.Adj u v) :
      u.2 ≠ v.2 ∧ ((u.2.val + 1) % (4 * t) = v.2.val ∨ (v.2.val + 1) % (4 * t) = u.2.val) := by
    refine ⟨fun h => he.ne (Prod.ext hEq h), ?_⟩
    change u ≠ v ∧ (_ ∨ _) at he
    rcases he with ⟨_, (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩)⟩
    · have hval := congrArg Fin.val hEq
      omega
    · exact Or.inl h
    · have hval := congrArg Fin.val hEq
      omega
    · exact Or.inr h
  have hNo (j : Fin t) (i i' : Fin (4 * t))
      (h : (i.val + 1) % (4 * t) = i'.val ∨ (i'.val + 1) % (4 * t) = i.val) (k l : Fin (4 * t)) :
      ¬ PairsCrossOn (row j).U (m j i) (m j i') (m j k) (m j l) := by
    intro he
    have hc := hCross j i i' k l he
    have hpEq (a : Fin (4 * t)) : port a = A.coordinates (R.point (P.last a)) := hPos _
    rcases h with h | h
    · exact hOrder i i' k l h (by simpa only [hpEq] using hc)
    · exact hOrder i' i k l h (by simpa only [hpEq] using swap_left_pairs_cross_on hc)
  let U := Fin t × Fin (4 * t)
  have hSection (u v : U) (h : u.1 = v.1) (e : H.Adj u v) :=
    exists_row_connector_between_adjacent_marks (hT u.1.succ).2.1 (m u.1) Q (hm u.1) hQDisU
      (fun i => inter_comm (Q i).U (row u.1).U ▸ hContact i u.1) (hHor h e).1 (hNo _ _ _ (hHor h e).2)
  choose J F x y hJ hJP hJGap hF hFP hx hy hFAvoid using hSection
  have hAttach (u v : U) (h : u.1 = v.1) (e : H.Adj u v) :
      (∃ k ∈ C u, x u v h e = pos ((L u.2).getVert k)) ∧
      (∃ k ∈ C v, y u v h e = pos ((L v.2).getVert k)) := by
    have hxF : x u v h e ∈ (F u v h e).V := by
      obtain ⟨W, _, hFV, _⟩ := hFP u v h e
      rw [hFV]
      exact W.start_mem_support
    have hyF : y u v h e ∈ (F u v h e).V := by
      obtain ⟨W, _, hFV, _⟩ := hFP u v h e
      rw [hFV]
      exact W.end_mem_support
    have hxT := (hJ u v h e).1 ((hF u v h e).1 hxF)
    have hyT := (hJ u v h e).1 ((hF u v h e).1 hyF)
    obtain ⟨a, ha, ha'⟩ := hLV u.2 ▸ hx u v h e
    obtain ⟨b, hb, hb'⟩ := hLV v.2 ▸ hy u v h e
    obtain ⟨p, hpa, hp⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨q, hqb, hq⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    subst a b
    exact ⟨⟨p, ⟨hp, ha'.symm ▸ hxT⟩, ha'.symm⟩, ⟨q, ⟨hq, hb'.symm ▸ (h ▸ hyT)⟩, hb'.symm⟩⟩
  let first (u v : U) := if h : u.1 = v.1 ∧ H.Adj u v then (hAttach u v h.1 h.2).1.choose else 0
  let last (u v : U) := if h : u.1 = v.1 ∧ H.Adj u v then (hAttach u v h.1 h.2).2.choose else 0
  have hA' (u v : U) (h : u.1 = v.1) (e : H.Adj u v) : first u v ∈ C u ∧ last u v ∈ C v ∧
      x u v h e = pos ((L u.2).getVert (first u v)) ∧ y u v h e = pos ((L v.2).getVert (last u v)) := by
    rw [show first u v = _ from dite_eq_left ⟨h, e⟩, show last u v = _ from dite_eq_left ⟨h, e⟩]
    exact ⟨(hAttach u v h e).1.choose_spec.1, (hAttach u v h e).2.choose_spec.1,
      (hAttach u v h e).1.choose_spec.2, (hAttach u v h e).2.choose_spec.2⟩
  have hRoute (u v : U) (h : u.1 = v.1) (e : H.Adj u v) :
      ∃ p : G.Walk ((L u.2).getVert (first u v)) ((L v.2).getVert (last u v)),
        p.IsPath ∧ pos '' twWalkVertices p = (F u v h e).V := by
    refine exists_simple_path_of_path_subdrawing pos hRange hAdj
      ((hF u v h e).trans ((hJ u v h e).trans (hT u.1.succ).1)) ?_
    rw [← (hA' u v h e).2.2.1, ← (hA' u v h e).2.2.2]
    exact hFP u v h e
  choose route _ hRouteV using hRoute
  have hAV (u v : U) (h : u.1 = v.1) (e : H.Adj u v) (i : Fin (4 * t)) :
      twWalkVertices (route u v h e) ∩ twWalkVertices (L i) ⊆
        {(L u.2).getVert (first u v), (L v.2).getVert (last u v)} := by
    intro z hz
    have hMem := hFAvoid u v h e i ⟨hRouteV u v h e ▸ mem_image_of_mem pos hz.1,
      hLV i ▸ mem_image_of_mem pos hz.2⟩
    rcases hMem with hz' | hz'
    · exact Or.inl (pos.injective (hz'.trans (hA' u v h e).2.2.1))
    · exact Or.inr (pos.injective (hz'.trans (hA' u v h e).2.2.2))
  have hSect (u v : U) (h : u.1 = v.1) (e : H.Adj u v) {z : V}
      (hz : z ∈ twWalkVertices (route u v h e)) : pos z ∈ (J u v h e).V :=
    (hF u v h e).1 (hRouteV u v h e ▸ mem_image_of_mem pos hz)
  have hRoutes (u v : U) (h : u.1 = v.1) (e : H.Adj u v)
      (a b : U) (h' : a.1 = b.1) (e' : H.Adj a b) (hne : s(u, v) ≠ s(a, b)) :
      twWalkVertices (route u v h e) ∩ twWalkVertices (route a b h' e') ⊆
        {(L u.2).getVert (first u v), (L v.2).getVert (last u v)} := by
    intro z hz
    have hzJ := hSect u v h e hz.1
    have hzJ' := hSect a b h' e' hz.2
    by_cases hRow : u.1 = a.1
    · let j := u.1
      have hRow' : j = a.1 := hRow
      have hJ₂ : (J a b h' e').IsSubdrawing (row j) := by rw [hRow']; exact hJ a b h' e'
      have hPath₂ : (J a b h' e').IsPathBetween (m j a.2) (m j b.2) := by rw [hRow']; exact hJP a b h' e'
      have hGap₂ : (J a b h' e').U ∩ range (m j) ⊆ {m j a.2, m j b.2} := by rw [hRow']; exact hJGap a b h' e'
      have hDiff : ({m j u.2, m j v.2} : Set EuclideanPlane) ≠ {m j a.2, m j b.2} := by
        intro hEq
        have hUa := (m j).injective
        have hu : u.2 = a.2 ∨ u.2 = b.2 := by
          have hu' : m j u.2 ∈ ({m j a.2, m j b.2} : Set EuclideanPlane) := hEq ▸ Or.inl rfl
          exact hu'.elim (fun h => Or.inl (hUa h)) (fun h => Or.inr (hUa h))
        have hv : v.2 = a.2 ∨ v.2 = b.2 := by
          have hv' : m j v.2 ∈ ({m j a.2, m j b.2} : Set EuclideanPlane) := hEq ▸ Or.inr rfl
          exact hv'.elim (fun h => Or.inl (hUa h)) (fun h => Or.inr (hUa h))
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact (hHor h e).1 (hu.trans hv.symm)
        · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext hRow hu, Prod.ext (h.symm.trans (hRow.trans h')) hv⟩))
        · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext (hRow.trans h') hu, Prod.ext (h.symm.trans hRow) hv⟩))
        · exact (hHor h e).1 (hu.trans hv.symm)
      have hzLeft : pos z ∈ (J u v h e).U := (J u v h e).V_subset_U hzJ
      have hzRight : pos z ∈ (J a b h' e').U := (J a b h' e').V_subset_U hzJ'
      have hMarks (i k : Fin (4 * t)) : ({m j i, m j k} : Set EuclideanPlane) ⊆ range (m j) :=
        pair_subset_iff.mpr ⟨mem_range_self _, mem_range_self _⟩
      have hLeft := (m j).injective.ne (hHor h e).1
      have hRight := (m j).injective.ne (hHor h' e').1
      have hSep := disjoint_circuit_section_interiors (GM14.isOArc_of_isCircuit (hT j.succ).2.1)
        hLeft hRight (GM14.isLine_of_isPathBetween (hJP u v h e) hLeft)
        (GM14.isLine_of_isPathBetween hPath₂ hRight) (hJ u v h e).U_subset hJ₂.U_subset
        (hJGap u v h e) hGap₂ (hMarks _ _) (hMarks _ _) hDiff
      by_cases hzM : pos z ∈ ({m j u.2, m j v.2} : Set EuclideanPlane)
      · rcases hzM with hzM | hzM
        · have hzQ := (hLV u.2).symm ▸ (hzM.symm ▸ (hm j u.2).2)
          obtain ⟨x, hx, he⟩ := hzQ
          exact hAV u v h e u.2 ⟨hz.1, pos.injective he ▸ hx⟩
        · have hzQ := (hLV v.2).symm ▸ (hzM.symm ▸ (hm j v.2).2)
          obtain ⟨x, hx, he⟩ := hzQ
          exact hAV u v h e v.2 ⟨hz.1, pos.injective he ▸ hx⟩
      · by_cases hzM' : pos z ∈ ({m j a.2, m j b.2} : Set EuclideanPlane)
        · rcases hzM' with hzM' | hzM'
          · have hzQ := (hLV a.2).symm ▸ (hzM'.symm ▸ (hm j a.2).2)
            obtain ⟨x, hx, he⟩ := hzQ
            exact hAV u v h e a.2 ⟨hz.1, pos.injective he ▸ hx⟩
          · have hzQ := (hLV b.2).symm ▸ (hzM'.symm ▸ (hm j b.2).2)
            obtain ⟨x, hx, he⟩ := hzQ
            exact hAV u v h e b.2 ⟨hz.1, pos.injective he ▸ hx⟩
        · exact (Set.disjoint_left.mp hSep ⟨hzLeft, hzM⟩ ⟨hzRight, hzM'⟩).elim
    · exact (Set.disjoint_left.mp (hTDis ((Fin.succ_injective _).ne hRow)) ((hJ u v h e).1 hzJ)
        ((hJ a b h' e').1 hzJ')).elim
  have hFKeep (u v : U) (h : u.1 = v.1) (e : H.Adj u v) : twWalkVertices (route u v h e) ⊆ B.vertexSet :=
    fun _ hz => hKeep ((hT u.1.succ).1.1 ((hJ u v h e).1 (hSect u v h e hz)))
  obtain ⟨M, hRoot, hM⟩ := exists_shallow_grid_model_of_column_intervals hH L hL hLDis lo hi hInterval
    (fun {_ _} h i => hRowOrder h i) first last route
    (fun u v h e => ⟨⟨(hLowLe u).trans (hLowMin u _ (hA' u v h e).1), hHiMax u _ (hA' u v h e).1⟩,
      ⟨(hLowLe v).trans (hLowMin v _ (hA' u v h e).2.1), hHiMax v _ (hA' u v h e).2.1⟩⟩)
    hAV hRoutes B.vertexSet hLU hFKeep
  refine ⟨M, ?_, fun u => (hM u).trans hBV.subset⟩
  intro i
  have h0 : 0 ∈ Icc (lo (⟨0, ht⟩, i)) (hi (⟨0, ht⟩, i)) := ⟨by simp [lo], Nat.zero_le _⟩
  simpa only [Walk.getVert_zero] using hRoot (⟨0, ht⟩, i) 0 h0

end Paper2.ExtTW2022
