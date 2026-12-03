module

public import Paper2.Surfaces.KleinFacePatches
import GraphMinor.Compute.Bridge13
import GraphMinor.GM01.Basic
import GraphMinor.GM09.Basic
import GraphMinor.GM11.Walks
import GraphMinor.GM16.SubdivisionPathDrawings
import GraphMinor.GM16.SubdivisionCentreCover
import GraphMinor.GM16.DrawingFamilyCompatibility
import GraphMinor.GM16.DrawingGraphPaths
import GraphMinor.GM16.FiniteDrawingUnion
import GraphMinor.GM16.GraphIsoUnion
import GraphMinor.GM16.GraphIsoEdgeEnds

/-! Realise subdivision paths on the existing edge arcs and retain the
closed edge sets that make up each face boundary. -/

public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set Topology GraphMinor Graph Surface GM09 GM16

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private def graphOfSubgraph (K : H.Subgraph) : Graph W (Sym2 W) :=
  GM01.toGraph {
    verts := K.verts
    Adj := K.Adj
    adj_sub := fun h => (SimpleGraph.top_adj _ _).mpr h.adj_sub.ne
    edge_vert := K.edge_vert
    symm := K.symm }

private def simpleGraphDrawing {s : SurfaceKind} (D : SimpleDrawing s G) :
    GraphDrawing (Graph.ofSimpleGraph G) s.Space where
  drawing := D.drawing
  iso := by
    let fv : V(Graph.ofSimpleGraph G) ≃ D.drawing.V :=
      (Equiv.Set.univ V).trans D.vertex
    refine ⟨fv,D.edge,isLink_iff_of_edge_ends
      (P := Graph.ofSimpleGraph G) (Q := D.drawing.toGraph) fv D.edge ?_⟩
    rintro ⟨⟨u,v⟩,h⟩
    let u' : V(Graph.ofSimpleGraph G) := ⟨u,mem_univ _⟩
    let v' : V(Graph.ofSimpleGraph G) := ⟨v,mem_univ _⟩
    let e : G.edgeSet := ⟨s(u,v),h⟩
    refine ⟨u',v',⟨rfl,h⟩,(D.edge e).property,(D.vertex u).property,
      (D.vertex v).property,?_⟩
    ext z
    constructor
    · rintro ⟨hz,hv⟩
      let x := D.vertex.symm ⟨z,hv⟩
      have hx : (D.vertex x).val = z :=
        congrArg Subtype.val (D.vertex.apply_symm_apply ⟨z,hv⟩)
      have hEdge : x ∈ e.val := (D.incident x e).mp (hx.symm ▸ hz)
      rcases Sym2.mem_iff.mp hEdge with rfl | rfl
      · exact Or.inl hx.symm
      · exact Or.inr hx.symm
    · rintro (rfl | rfl)
      · exact ⟨(D.incident u e).mpr (Sym2.mem_mk_left _ _),(D.vertex u).property⟩
      · exact ⟨(D.incident v e).mpr (Sym2.mem_mk_right _ _),(D.vertex v).property⟩

private def subgraphDrawingOfGraph {s : SurfaceKind} {K : H.Subgraph}
    (D : GraphDrawing (graphOfSubgraph K) s.Space) : SubgraphDrawing s K where
  drawing := D.drawing
  vertex := D.iso.vertexEquiv
  edge := D.iso.edgeEquiv
  incident := by
    rintro w ⟨⟨u,v⟩,h⟩
    let u' : K.verts := ⟨u,h.fst_mem⟩
    let v' : K.verts := ⟨v,h.snd_mem⟩
    let e : K.edgeSet := ⟨s(u,v),h⟩
    have hl := (D.iso.isLink_iff e u' v').mp ⟨rfl,h⟩
    change (D.iso.vertexEquiv w).val ∈ closure (D.iso.edgeEquiv e).val ↔ _
    have hw : (D.iso.vertexEquiv w).val ∈ closure (D.iso.edgeEquiv e).val ↔
        (D.iso.vertexEquiv w).val ∈ closure (D.iso.edgeEquiv e).val ∩ D.drawing.V :=
      ⟨fun h => ⟨h,(D.iso.vertexEquiv w).property⟩,And.left⟩
    rw [hw,hl.2.2.2, Sym2.mem_iff]
    exact or_congr (by
      constructor
      · intro he
        exact congrArg Subtype.val (D.iso.vertexEquiv.injective (Subtype.ext he))
      · intro he
        exact congrArg (fun x : K.verts => (D.iso.vertexEquiv x).val) (Subtype.ext he)) (by
      constructor
      · intro he
        exact congrArg Subtype.val (D.iso.vertexEquiv.injective (Subtype.ext he))
      · intro he
        exact congrArg (fun x : K.verts => (D.iso.vertexEquiv x).val) (Subtype.ext he))

private theorem path_graph_eq {u v : W} (p : H.Walk u v) :
    walkSubgraph p.toGraphWalk = graphOfSubgraph p.toSubgraph := by
  have hEdges : p.toGraphWalk.edges = p.edges := by
    induction p with
    | nil => rfl
    | cons h q ih =>
      change _ :: q.toGraphWalk.edges = _ :: q.edges
      rw [ih]
      rfl
  ext e x y
  · rw [vertexSet_walkSubgraph,Walk.support_toGraphWalk,graphOfSubgraph,GM01.vertexSet_toGraph]
    exact (Walk.mem_verts_toSubgraph _).symm
  · rw [walkSubgraph_isLink, Graph.ofSimpleGraph_isLink, hEdges]
    change _ ↔ e = s(x,y) ∧ p.toSubgraph.Adj x y
    constructor
    · rintro ⟨he,hxy,_⟩
      exact ⟨hxy,p.mem_edges_toSubgraph.mpr (hxy ▸ he)⟩
    · rintro ⟨rfl,hxy⟩
      exact ⟨p.mem_edges_toSubgraph.mp hxy,rfl,H.mem_edgeSet.mpr hxy.adj_sub⟩

private theorem Subdivision.path_subgraph_eq (M : Subdivision G H)
    {a b c d : V} (h : G.Adj a b) (h' : G.Adj c d) (he : s(a,b) = s(c,d)) :
    (M.path h).toSubgraph = (M.path h').toSubgraph := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · rw [show M.path h' = (M.path h).reverse from M.reverse h, Walk.toSubgraph_reverse]

private theorem Subdivision.image_edge_iff (M : Subdivision G H)
    (u v : G.edgeSet → V) (hE : ∀ e, e.val = s(u e,v e))
    (hAdj : ∀ e, G.Adj (u e) (v e)) (C : G.Subgraph) (e : Sym2 W) :
    e ∈ (M.image C).edgeSet ↔ ∃ f : G.edgeSet, f.val ∈ C.edgeSet ∧
      e ∈ (M.path (hAdj f)).toSubgraph.edgeSet := by
  obtain ⟨x,y⟩ := e
  constructor
  · rintro ⟨a,b,hC,hxy⟩
    let f : G.edgeSet := ⟨s(a,b),C.adj_sub hC⟩
    refine ⟨f,hC,?_⟩
    exact M.path_subgraph_eq (C.adj_sub hC) (hAdj f) (hE f) ▸ hxy
  · rintro ⟨f,hCf,hxy⟩
    have hC : C.Adj (u f) (v f) := (show s(u f,v f) ∈ C.edgeSet from hE f ▸ hCf)
    exact ⟨u f,v f,hC,hxy⟩

private theorem drawing_support_eq_edge_closures {s : SurfaceKind} (D : Drawing s.Space)
    (hIncident : ∀ x ∈ D.V, ∃ e : D.E, x ∈ closure e.val) :
    D.U = ⋃ e : D.E, closure e.val := by
  rw [D.U_eq]
  ext x
  simp only [mem_union, mem_iUnion, Subtype.exists]
  constructor
  · rintro (hx | hx)
    · obtain ⟨e,he⟩ := hIncident x hx
      exact ⟨e.val,e.property,he⟩
    · exact hx
  · exact Or.inr

set_option maxHeartbeats 800000 in
/-- Realise a subdivision with no isolated source vertices on the
original support, preserving the union of the closed edge arcs for
every prescribed subgraph. -/
theorem Subdivision.exists_drawing_preserving_rims {s : SurfaceKind} [T2Space s.Space]
    [Finite V] (M : Subdivision G H) (base : SimpleDrawing s G)
    (hIncident : ∀ v, ∃ w, G.Adj v w) :
    ∃ D : SubgraphDrawing s (M.image ⊤), D.drawing.U = base.drawing.U ∧
      ∀ C : G.Subgraph,
        (⋃ e : (M.image ⊤).edgeSet, ⋃ (_ : e.val ∈ (M.image C).edgeSet),
          closure (D.edge e).val) =
        ⋃ f : G.edgeSet, ⋃ (_ : f.val ∈ C.edgeSet), closure (base.edge f).val := by
  classical
  have hEnds (e : G.edgeSet) : ∃ u v, e.val = s(u,v) ∧ G.Adj u v := by
    obtain ⟨⟨u,v⟩,h⟩ := e
    exact ⟨u,v,rfl,h⟩
  choose u v hE hAdj using hEnds
  let P (e : G.edgeSet) := graphOfSubgraph (M.path (hAdj e)).toSubgraph
  let N := graphOfSubgraph (M.image ⊤)
  let Γ := simpleGraphDrawing base
  have hP (e : G.edgeSet) : P e ≤ N := by
    refine ⟨fun z hz => Or.inr ⟨u e,v e,hAdj e,(Walk.mem_verts_toSubgraph _).mp hz⟩,?_⟩
    rintro a x y ⟨rfl,hxy⟩
    exact ⟨rfl,⟨u e,v e,hAdj e,hxy⟩⟩
  have hPath (e : G.edgeSet) : IsGraphPathWithEnds N (P e) (M.branch (u e)) (M.branch (v e)) := by
    have h := isGraphPathWithEnds_walkSubgraph (Walk.isSimple_toGraphWalk (M.isPath (hAdj e)))
    rw [path_graph_eq] at h
    exact ⟨hP e,h.2⟩
  have hRange (e : G.edgeSet) : V(P e) ∩ range M.branch = {M.branch (u e),M.branch (v e)} := by
    ext x
    constructor
    · rintro ⟨hx,⟨w,rfl⟩⟩
      exact (M.no_inner_branch (hAdj e) w ((Walk.mem_verts_toSubgraph _).mp hx)).imp
        (congrArg M.branch) (congrArg M.branch)
    · rintro (rfl | rfl)
      · exact ⟨(hPath e).left_mem,mem_range_self _⟩
      · exact ⟨(hPath e).right_mem,mem_range_self _⟩
  have hPaths (e : G.edgeSet) :
      ∃ a b, e.val = s(a,b) ∧ G.Adj a b ∧
        IsGraphPathWithEnds N (P e) (M.branch a) (M.branch b) ∧
        V(P e) ∩ range M.branch = {M.branch a,M.branch b} :=
    ⟨u e,v e,hE e,hAdj e,hPath e,hRange e⟩
  have hPathOnly (e : G.edgeSet) :
      ∃ a b, e.val = s(a,b) ∧ IsGraphPathWithEnds N (P e) (M.branch a) (M.branch b) :=
    ⟨u e,v e,hE e,hPath e⟩
  have hInterV (e f : G.edgeSet) (he : e ≠ f) : V(P e) ∩ V(P f) ⊆ range M.branch := by
    rintro x ⟨hx,hx'⟩
    have hNe : s(u e,v e) ≠ s(u f,v f) := fun h => he
      (Subtype.ext ((hE e).trans (h.trans (hE f).symm)))
    obtain ⟨a,hx,_,_⟩ := M.disjoint_paths (hAdj e) (hAdj f) hNe
      x ((Walk.mem_verts_toSubgraph _).mp hx) ((Walk.mem_verts_toSubgraph _).mp hx')
    exact ⟨a,hx.symm⟩
  have hInterE (e f : G.edgeSet) (he : e ≠ f) : Disjoint (E(P e)) (E(P f)) := by
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ hx hy
    change (M.path (hAdj e)).toSubgraph.Adj x y at hx
    change (M.path (hAdj f)).toSubgraph.Adj x y at hy
    have hNe : s(u e,v e) ≠ s(u f,v f) := fun h => he
      (Subtype.ext ((hE e).trans (h.trans (hE f).symm)))
    obtain ⟨a,ha,hae,haf⟩ := M.disjoint_paths (hAdj e) (hAdj f) hNe
      x ((Walk.mem_verts_toSubgraph _).mp hx.fst_mem) ((Walk.mem_verts_toSubgraph _).mp hy.fst_mem)
    obtain ⟨b,hb,hbe,hbf⟩ := M.disjoint_paths (hAdj e) (hAdj f) hNe
      y ((Walk.mem_verts_toSubgraph _).mp hx.snd_mem) ((Walk.mem_verts_toSubgraph _).mp hy.snd_mem)
    have hab : a ≠ b := fun h => hx.adj_sub.ne (ha.trans ((congrArg M.branch h).trans hb.symm))
    exact hNe (Sym2.eq_of_ne_mem hab (Sym2.mem_iff.mpr hae) (Sym2.mem_iff.mpr hbe)
      (Sym2.mem_iff.mpr haf) (Sym2.mem_iff.mpr hbf))
  have hCover := subdivision_centres_subset_path_union M.branch P hPathOnly hIncident
  have hVN : V(N) = ⋃ e, V(P e) := by
    refine subset_antisymm ?_ (iUnion_subset fun e => (hP e).vertexSet_mono)
    rintro x (⟨a,_,rfl⟩ | ⟨a,b,hab,hx⟩)
    · exact hCover (mem_range_self a)
    · let e : G.edgeSet := ⟨s(a,b),hab⟩
      refine mem_iUnion_of_mem e ?_
      change x ∈ (M.path (hAdj e)).toSubgraph.verts
      rw [← M.path_subgraph_eq hab (hAdj e) (hE e)]
      exact (Walk.mem_verts_toSubgraph _).mpr hx
  have hEN : E(N) = ⋃ e, E(P e) := by
    ext e
    change e ∈ (M.image ⊤).edgeSet ↔ _
    rw [M.image_edge_iff u v hE hAdj]
    simp only [Subgraph.edgeSet_top, mem_iUnion]
    exact ⟨fun ⟨f,_,hf⟩ => ⟨f,hf⟩,fun ⟨f,hf⟩ => ⟨f,f.property,hf⟩⟩
  obtain ⟨D,hDU,hCentre,hMeetV,hMeet⟩ :=
    exists_subdivision_path_drawings M.branch M.branch.injective P hPaths Γ
  obtain ⟨J,hJU,hJV,hJE⟩ := exists_drawing_of_finite_drawings
    (Set.toFinite (univ : Set G.edgeSet)) Γ.drawing.finite_V (fun e => (D e).drawing)
    (fun e _ => hMeetV e) (fun e _ f _ hne => hMeet e f hne)
  simp only [mem_univ,iUnion_true] at hJU hJV hJE
  have hVCover : Γ.drawing.V ⊆ ⋃ e, (D e).drawing.V := by
    intro x hx
    obtain ⟨a,rfl⟩ := range_simpleDrawingVertex Γ ▸ hx
    obtain ⟨e,he⟩ := mem_iUnion.mp (hCover (mem_range_self a))
    exact mem_iUnion_of_mem e
      (hCentre e a ⟨M.branch a,he⟩ rfl ▸ ((D e).iso.vertexEquiv ⟨M.branch a,he⟩).property)
  have hJV' := hJV.trans (union_eq_self_of_subset_left hVCover)
  have hQ (e : G.edgeSet) : (D e).drawing.toGraph ≤ J.toGraph :=
    toGraph_le_of_isSubdrawing ⟨fun _ hx => hJV'.symm ▸ mem_iUnion_of_mem e hx,
      fun _ hx => hJE.symm ▸ mem_iUnion_of_mem e hx⟩
  obtain ⟨hvF,hvB⟩ := drawing_family_vertex_maps_compatible P D M.branch (simpleDrawingVertex Γ)
    hInterV (fun e f h => range_simpleDrawingVertex Γ ▸ hMeet e f h)
    (source_centre_mem_of_path_drawing_support M.branch P
      (fun e => ⟨u e,v e,hE e,hAdj e,hPath e⟩) Γ D hDU) hCentre
  have heF (e f : G.edgeSet) (x : Sym2 W) (hx : x ∈ E(P e)) (hy : x ∈ E(P f)) :
      ((D e).iso.edgeEquiv ⟨x,hx⟩).val = ((D f).iso.edgeEquiv ⟨x,hy⟩).val := by
    by_cases h : e = f
    · subst f
      rfl
    · exact ((Set.disjoint_left.mp (hInterE e f h)) hx hy).elim
  have heB (e f : G.edgeSet) (a : Set s.Space)
      (ha : a ∈ (D e).drawing.E) (hb : a ∈ (D f).drawing.E) :
      ((D e).iso.edgeEquiv.symm ⟨a,ha⟩).val = ((D f).iso.edgeEquiv.symm ⟨a,hb⟩).val := by
    by_cases h : e = f
    · subst f
      rfl
    · exact (Set.disjoint_left.mp (drawing_family_edges_disjoint
        (fun e => (D e).drawing) Γ.drawing.V hMeetV hMeet h) ha hb).elim
  obtain ⟨φ,_,hφE⟩ := exists_iso_of_subgraph_unions P (fun e => (D e).drawing.toGraph)
    hP hQ (fun e => (D e).iso) hVN hEN hJV' hJE hvF hvB heF heB
  let L : SubgraphDrawing s (M.image ⊤) :=
    subgraphDrawingOfGraph (show GraphDrawing N s.Space from ⟨J,φ⟩)
  have hJU' : J.U = Γ.drawing.U := by
    rw [hJU,Γ.drawing.U_eq]
    apply congrArg (fun X : Set s.Space => Γ.drawing.V ∪ X)
    ext x
    constructor
    · intro hx
      obtain ⟨e,hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨(Γ.iso.edgeEquiv e).val,(Γ.iso.edgeEquiv e).property,hDU e ▸ hxe⟩
    · intro hx
      obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
      let f := Γ.iso.edgeEquiv.symm ⟨e,he⟩
      apply mem_iUnion_of_mem f
      rw [hDU f]
      have hMap : (Γ.iso.edgeEquiv f).val = e :=
        congrArg Subtype.val (Γ.iso.edgeEquiv.apply_symm_apply ⟨e,he⟩)
      exact hMap.symm ▸ hxe
  have hPiece (f : G.edgeSet) :
      (D f).drawing.U = ⋃ e : E(P f), closure ((D f).iso.edgeEquiv e).val := by
    have hLocal := drawing_support_eq_edge_closures (D f).drawing (by
      intro z hz
      let x := (D f).iso.vertexEquiv.symm ⟨z,hz⟩
      let q := M.path (hAdj f)
      have hnil : ¬ q.Nil := fun h => (hAdj f).ne (M.branch.injective
        (((M.isPath (hAdj f)).nil_iff_eq).mp h))
      have hx : x.val ∈ q.support := (Walk.mem_verts_toSubgraph q).mp x.property
      obtain ⟨e,he,hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hx
      have he' : e ∈ E(P f) := q.mem_edges_toSubgraph.mpr he
      have hcl := (subgraphDrawingOfGraph (D f)).incident x ⟨e,he'⟩
      refine ⟨(D f).iso.edgeEquiv ⟨e,he'⟩,?_⟩
      have hzx : ((D f).iso.vertexEquiv x).val = z :=
        congrArg Subtype.val ((D f).iso.vertexEquiv.apply_symm_apply ⟨z,hz⟩)
      exact hzx ▸ hcl.mpr hxe)
    rw [hLocal]
    ext x
    constructor
    · intro hx
      obtain ⟨e,he⟩ := mem_iUnion.mp hx
      refine mem_iUnion_of_mem ((D f).iso.edgeEquiv.symm e) ?_
      rw [(D f).iso.edgeEquiv.apply_symm_apply e]
      exact he
    · intro hx
      obtain ⟨e,he⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem ((D f).iso.edgeEquiv e) he
  refine ⟨L,hJU',fun C => ?_⟩
  have hDUB (f : G.edgeSet) : (D f).drawing.U = closure (base.edge f).val := hDU f
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨f,hf,hef⟩ := (M.image_edge_iff u v hE hAdj C e.val).mp he
    have hEq := hφE f ⟨e.val,hef⟩
    change x ∈ closure (φ.edgeEquiv e).val at hxe
    rw [show (φ.edgeEquiv e).val = ((D f).iso.edgeEquiv ⟨e.val,hef⟩).val from hEq] at hxe
    exact mem_iUnion₂.mpr ⟨f,hf,hDUB f ▸ (hPiece f).symm ▸ mem_iUnion_of_mem _ hxe⟩
  · intro hx
    obtain ⟨f,hf,hxf⟩ := mem_iUnion₂.mp hx
    have hxD : x ∈ (D f).drawing.U := (hDUB f).symm ▸ hxf
    obtain ⟨e,he⟩ := mem_iUnion.mp (hPiece f ▸ hxD)
    let e' : (M.image ⊤).edgeSet := ⟨e.val,(hP f).edgeSet_mono e.property⟩
    exact mem_iUnion₂.mpr ⟨e',(M.image_edge_iff u v hE hAdj C e.val).mpr ⟨f,hf,e.property⟩,
      (hφE f e).symm ▸ he⟩

/-- A split preserves the existence of a neighbour at every vertex. -/
theorem hasNeighbour_of_conformingExpansion {A B : GraphWithDisks}
    (hAB : Relation.ReflTransGen ConformingStep A B)
    (hA : ∀ v, ∃ w, A.graph.Adj v w) : ∀ v, ∃ w, B.graph.Adj v w := by
  induction hAB with
  | refl => exact hA
  | @tail A' B _ hStep ih =>
    obtain ⟨v,T,_,rfl⟩ := hStep
    have hNew : T.graph.Adj (some v) none := Or.inl (Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩)
    intro u
    cases u with
    | none => exact ⟨some v,hNew.symm⟩
    | some a =>
      by_cases he : a = v
      · exact ⟨none,he.symm ▸ hNew⟩
      · obtain ⟨b,hab⟩ := ih a
        exact ⟨T.endpoint b a,T.endpoint_of_ne he ▸ T.adj_endpoint hab⟩

/-- The local planarity certificate on a subdivision of a facial drawing
realises the host on the same surface. -/
theorem Subdivision.exists_surface_drawing_of_locallyPlanar {s : SurfaceKind} [T2Space s.Space]
    [Finite V] [Finite W] (M : Subdivision G H) (base : SimpleDrawing s G)
    (hIncident : ∀ v, ∃ w, G.Adj v w) {D : Disks G}
    (localPlanarity : LocallyPlanar (M.image ⊤) (M.image '' D))
    (hCircuit : ∀ C ∈ D, IsCircuit C) (disc : D → Set s.Space)
    (hDisc : ∀ C, IsClosedDisc (disc C))
    (hRim : ∀ C, discBd (disc C) =
      ⋃ e : G.edgeSet, ⋃ (_ : e.val ∈ C.val.edgeSet), closure (base.edge e).val)
    (hFaces : Pairwise fun C C' =>
      Disjoint (disc C \ discBd (disc C)) (disc C' \ discBd (disc C')))
    (hOff : ∀ C, Disjoint base.drawing.U (disc C \ discBd (disc C))) :
    Nonempty (SimpleDrawing s H) := by
  obtain ⟨L,hL,hR⟩ := M.exists_drawing_preserving_rims base hIncident
  have hBoundary : ∀ C ∈ M.image '' D, C ≤ M.image ⊤ := by
    rintro _ ⟨C,_,rfl⟩
    exact M.image_mono le_top
  classical
  have beforeExists (C : M.image '' D) : ∃ A : D, M.image A.val = C.val := by
    obtain ⟨A,hA,hEq⟩ := C.property
    exact ⟨⟨A,hA⟩,hEq⟩
  choose before hBefore using beforeExists
  have hBeforeInj : Function.Injective before := by
    intro C C' he
    exact Subtype.ext ((hBefore C).symm.trans
      ((congrArg (fun A : D => M.image A.val) he).trans (hBefore C')))
  refine exists_drawing_of_locallyPlanar_facial_discs localPlanarity hBoundary L
    (disc ∘ before) (fun C => hDisc (before C)) ?_ ?_ ?_ ?_
  · intro C x hx
    rw [← hBefore C] at hx ⊢
    exact M.exists_incident_edge_of_image (hCircuit _ (before C).property) hx
  · intro C
    rw [← hBefore C, hR]
    exact hRim (before C)
  · intro C C' hNe
    exact hFaces (hBeforeInj.ne hNe)
  · intro C
    rw [hL]
    exact hOff (before C)

end Paper2.Surfaces.HegdeThomas
