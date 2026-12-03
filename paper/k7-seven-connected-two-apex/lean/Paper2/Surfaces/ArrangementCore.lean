module

public import Paper2.Surfaces.ArrangementExterior
public import Paper2.Surfaces.VortexLiteralCore
import GraphMinor.GM11.Section85
import GraphMinor.GM11.Walks

/-! The linked drawing cleared outside the collars has literal incidence
in the host away from its designated regions. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation.Placed

open GraphMinor SimpleGraph Set Surface Topology GM11 GM14

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  (P : S.Placed ordinary s)

/-- Any drawn vertex of a society is on that society's boundary. -/
theorem drawn_mem_boundary (x : P.vertices) {i : I} (hx : x.val ∈ (S.society i).verts) :
    x.val ∈ S.boundary i := by
  obtain ⟨j,_,hj⟩ := (P.vertex_mem x.val).mp x.property
  by_cases h : i = j
  · exact h.symm ▸ hj
  · exact S.shared h ⟨hx,S.boundary_subset j hj⟩

/-- A literal exterior of the linked drawing has exactly the host
incidences away from the cleared closed regions and the major apices. -/
theorem exists_literal_cleared_drawing [Finite V] [T2Space s.Space] {J K : Type} {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order)
    (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    {outer z : K → Set s.Space} {lam : K → ℕ} {d : Set s.Space → Set s.Space → ℕ}
    (hZones : ∀ k, IsLambdaZoneAround P.drawing.drawing d (lam k) (z k) (outer k))
    (hNest : ∀ j, ∃ k, inner j ⊆ outer k)
    (hVortices : ∀ i ∉ ordinary, ∃ k, P.disc i ⊆ outer k) :
    ∃ Q : LiteralDrawing G s, Q.drawing.drawing =
      P.drawing.drawing.interSet (univ \ ⋃ k, outer k) ∧ Disjoint Q.vertices A ∧
      Q.IncidenceOutsideFaces major (range outer) ∧
      (∀ x : Q.vertices, x.val ∈ P.vertices ∧ (Q.drawing.vertex x).val = P.point x.val) ∧
      ∀ e : Q.graph.edgeSet, ∃ f : P.Edge, (P.drawing.edge f).val = (Q.drawing.edge e).val ∧
        Sym2.map Subtype.val e.val = s((P.graph.left f).val,(P.graph.right f).val) := by
  classical
  let Γ := P.drawing.drawing.interSet (univ \ ⋃ k, outer k)
  have hΓ : Γ.IsSubdrawing P.drawing.drawing := interSet_isSub
  have hClosed : IsClosed (univ \ ⋃ k, outer k) :=
    isClosed_univ.sdiff (isOpen_iUnion (fun k => (hZones k).isOpenDisc.1))
  have hDis : Disjoint Γ.U (⋃ j, inner j) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hIn
    obtain ⟨j,hj⟩ := mem_iUnion.mp hIn
    obtain ⟨k,hk⟩ := hNest j
    exact (interSet_U_subset hClosed hp).2 (mem_iUnion.mpr ⟨k,hk hj⟩)
  let Q := P.literalOutside hConn hMajor hMajorA τ hOrder inner hFit Γ hΓ hDis
  have hAvoidA (x : P.vertices) : x.val ∉ A := by
    obtain ⟨j,_,hj⟩ := (P.vertex_mem x.val).mp x.property
    exact fun h => Set.disjoint_left.mp (S.verts_outside j) (S.boundary_subset j hj) h
  refine ⟨Q,rfl,Set.disjoint_left.mpr ?_,?_,?_,?_⟩
  · intro x hx
    exact hAvoidA ⟨x,hx.choose⟩
  · intro x y _ hyM hxy hAway
    let u : P.vertices := ⟨x.val,x.property.choose⟩
    have hPos : (Q.drawing.vertex x).val = P.point x.val := (P.point_drawn u).symm
    have hOutside (i : I) (hx : x.val ∈ (S.society i).verts) (k : K)
        (hi : P.disc i ⊆ outer k) : False := by
      have hBoundary := P.boundary_points i ⟨x.val,P.drawn_mem_boundary u hx,rfl⟩
      have hDisc : P.point x.val ∈ P.disc i :=
        (P.disc_closed i).isClosed.closure_eq ▸ hBoundary.1
      exact hAway (outer k) (mem_range_self k) (hPos.symm ▸ subset_closure (hi hDisc))
    have hUncovered (i : I) (hx : x.val ∈ (S.society i).verts) (j : J) :
        ¬ P.disc i ⊆ inner j := by
      intro h
      obtain ⟨k,hk⟩ := hNest j
      exact hOutside i hx k (h.trans hk)
    have hyA : y ∉ A := fun h => by
      obtain ⟨i,hi⟩ := P.covers_vertices x.val (hAvoidA u)
      obtain ⟨j,hj⟩ := hFit y ⟨h,hyM⟩ i ⟨x.val,hi,hxy⟩
      exact hUncovered i hi j hj
    obtain ⟨i,hi⟩ := S.cover (hAvoidA u) hyA hxy
    have hxMem : x.val ∈ (S.society i).verts := (S.society i).edge_vert hi
    have hyMem : y ∈ (S.society i).verts :=
      (S.society i).edge_vert ((S.society i).symm.symm _ _ hi)
    have hiO : i ∈ ordinary := by
      by_contra h
      obtain ⟨k,hk⟩ := hVortices i h
      exact hOutside i hxMem k hk
    have hVerts := P.ordinary_verts_eq_boundary_of_uncovered hConn hMajor hMajorA
      τ hOrder inner hFit hiO (hUncovered i hxMem)
    have hxB : x.val ∈ S.boundary i := hVerts ▸ hxMem
    have hyB : y ∈ S.boundary i := hVerts ▸ hyMem
    let v : P.vertices := ⟨y,(P.vertex_mem y).mpr ⟨i,hiO,hyB⟩⟩
    have hne : u ≠ v := fun h => hxy.ne (congrArg (fun w : P.vertices => w.val) h)
    obtain ⟨e,⟨_,hEnds⟩,_⟩ := P.each_pair u v hiO hxB hyB hne
    have hIncU : (P.drawing.vertex u).val ∈ closure (P.drawing.edge e).val := by
      rw [P.drawing.incident]
      exact Sym2.mem_iff.mp (hEnds.symm ▸ Sym2.mem_mk_left u v)
    have hIncV : (P.drawing.vertex v).val ∈ closure (P.drawing.edge e).val := by
      rw [P.drawing.incident]
      exact Sym2.mem_iff.mp (hEnds.symm ▸ Sym2.mem_mk_right u v)
    have he : (P.drawing.edge e).val ∈ Γ.E := edge_mem_clear_zones_of_incident_outside
      hZones (P.drawing.edge e).property hIncU (fun k => hAway _ (mem_range_self k))
    have hvΓ : (P.drawing.vertex v).val ∈ Γ.V := by
      have h := Surface.Drawing.IsSubdrawing.closure_inter_V hΓ he
      exact (h.symm.subset ⟨hIncV,(P.drawing.vertex v).property⟩).2
    let w : Q.vertices := ⟨v.val,v.property,hvΓ⟩
    refine ⟨w,rfl,?_⟩
    have hnew : x ≠ w := fun h => hxy.ne (congrArg (fun q : Q.vertices => q.val) h)
    refine ⟨hnew,?_⟩
    rcases Sym2.eq_iff.mp hEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨⟨e,he⟩,Subtype.ext (congrArg (fun q : P.vertices => q.val) hl),
        Subtype.ext (congrArg (fun q : P.vertices => q.val) hr)⟩
    · exact Or.inr ⟨⟨e,he⟩,Subtype.ext (congrArg (fun q : P.vertices => q.val) hl),
        Subtype.ext (congrArg (fun q : P.vertices => q.val) hr)⟩
  · intro x
    exact ⟨x.property.choose,(P.point_drawn ⟨x.val,x.property.choose⟩).symm⟩
  · intro e
    let f := P.drawing.edge.symm ⟨(Q.drawing.edge e).val,hΓ.2 (Q.drawing.edge e).property⟩
    have hf : (P.drawing.edge f).val = (Q.drawing.edge e).val :=
      congrArg Subtype.val (P.drawing.edge.apply_symm_apply _)
    refine ⟨f,hf,?_⟩
    obtain ⟨⟨x,y⟩,hxy⟩ := Sym2.mk_surjective e.val
    change s(x,y) = e.val at hxy
    have he' : s(x,y) ∈ Q.graph.edgeSet := hxy.symm ▸ e.property
    have hAdj : Q.graph.Adj x y := he'
    have hMem (u : Q.vertices) (hu : u ∈ e.val) :
        u.val ∈ s((P.graph.left f).val,(P.graph.right f).val) := by
      let v : P.vertices := ⟨u.val,u.property.choose⟩
      have hPos : (P.drawing.vertex v).val = (Q.drawing.vertex u).val := rfl
      have hInc := (Q.drawing.incident u e).mpr hu
      rw [← hf,← hPos,P.drawing.incident] at hInc
      exact Sym2.mem_iff.mpr (hInc.imp (congrArg (fun z : P.vertices => z.val))
        (congrArg (fun z : P.vertices => z.val)))
    rw [← hxy]
    exact ((Sym2.mem_and_mem_iff (fun h => hAdj.ne (Subtype.ext h))).mp
      ⟨hMem x (hxy ▸ Sym2.mem_mk_left x y),hMem y (hxy ▸ Sym2.mem_mk_right x y)⟩).symm

/-- Clearing the outer zones retains a connected literal core carrying
the restricted respectful tangle. Low-order orientations of the linked
drawing restrict to this core. -/
theorem exists_respectful_literal_cleared_drawing
    [Finite V] [T2Space s.Space] [ConnectedSpace s.Space]
    {J K : Type} [Fintype K] {major : Set V} (hS : IsClosedSurface s.Space)
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order)
    (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    {outer z : K → Set s.Space} {γ : ℕ} {d : Set s.Space → Set s.Space → ℕ}
    (hMetric : HasTangleMetric P.drawing.drawing τ.order τ.orientation d)
    (hZones : ∀ k, IsLambdaZoneAround P.drawing.drawing d γ (z k) (outer k))
    (hDisjoint : Pairwise fun i j => Disjoint (closure (outer i)) (closure (outer j)))
    (hBudget : (4*γ+2)*Fintype.card K < τ.order)
    (hNest : ∀ j, ∃ k, inner j ⊆ outer k)
    (hVortices : ∀ i ∉ ordinary, ∃ k, P.disc i ⊆ outer k) :
    ∃ (Q : LiteralDrawing G s) (τ' : RespectfulTangle Q.drawing.drawing),
      Q.drawing.drawing = P.drawing.drawing.interSet (univ \ ⋃ k, outer k) ∧
      τ'.order = τ.order - (4*γ+2)*Fintype.card K ∧
      Q.graph.Connected ∧ Q.drawing.drawing.IsTwoCell ∧ Disjoint Q.vertices A ∧
      range outer ⊆ Q.drawing.drawing.R ∧ Q.IncidenceOutsideFaces major (range outer) ∧
      (∀ x : Q.vertices, x.val ∈ P.vertices ∧ (Q.drawing.vertex x).val = P.point x.val) ∧
      (∀ e : Q.graph.edgeSet, ∃ f : P.Edge, (P.drawing.edge f).val = (Q.drawing.edge e).val ∧
        Sym2.map Subtype.val e.val = s((P.graph.left f).val,(P.graph.right f).val)) ∧
      ∀ L R, (L,R) ∈ τ.orientation → Hypergraph.separationOrder L R < τ'.order →
        (L ∩ Q.drawing.drawing.toHypergraph,R ∩ Q.drawing.drawing.toHypergraph) ∈
          τ'.orientation := by
  classical
  obtain ⟨Q,hQ,hQA,hInc,hVertices,hLabels⟩ := P.exists_literal_cleared_drawing hConn hMajor hMajorA τ hOrder
    inner hFit hZones hNest hVortices
  have hDraw : drawingOutsideZones P.drawing.drawing outer Finset.univ = Q.drawing.drawing := by
    rw [hQ]
    simp [drawingOutsideZones]
  obtain ⟨T',d',hMetric',hRestrict⟩ := exists_tangle_after_clearing_vortex_zones hS hMetric
    Finset.univ z outer (fun i _ => hZones i) hDisjoint (by simpa using hBudget)
  rw [hDraw,Finset.card_univ] at hMetric' hRestrict
  let τ' : RespectfulTangle Q.drawing.drawing := ⟨_,T',hMetric'.1.2.1,hMetric'.1.2.2⟩
  refine ⟨Q,τ',hQ,rfl,?_,hMetric'.1.1,hQA,?_,hInc,hVertices,hLabels,hRestrict⟩
  · exact Q.drawing.connected_of_cellular_tangle hS hMetric'.1.1 τ'
  · rintro _ ⟨k,rfl⟩
    rw [hQ]
    exact zone_mem_regions_of_clear_zones hZones hDisjoint k

end Paper2.Surfaces.ApexSegregation.Placed
