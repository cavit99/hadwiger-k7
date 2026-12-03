module

public import Paper2.Surfaces.DesignatedFaces
public import Paper2.Surfaces.DrawingRelabel
public import GraphMinor.GM14.Defs
import GraphMinor.GM11.Walks
import GraphMinor.GM11.Regions
import GraphMinor.GM11.Section85
public import GraphMinor.GM11.Section88
import GraphMinor.GM11.Section810Connected
import GraphMinor.GM14.Section3
import GraphMinor.GM16.Section9Zones

/-! Transfer literal labels to the drawing left after clearing vortex zones. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph GM11 GM14 GM16

variable {V : Type} {G : SimpleGraph V} {s : SurfaceKind}

namespace SimpleDrawing

variable (D : SimpleDrawing s G) (Γ : Drawing s.Space)

/-- The subgraph carried by a subdrawing, with the original labels. -/
def subdrawingGraph (hΓ : Γ.IsSubdrawing D.drawing) : G.Subgraph where
  verts := {x | (D.vertex x).val ∈ Γ.V}
  Adj x y := ∃ h : G.Adj x y, (D.edge ⟨s(x,y),h⟩).val ∈ Γ.E
  adj_sub := fun ⟨h,_⟩ => h
  edge_vert := by
    rintro x y ⟨hxy, he⟩
    have hInc := (D.incident x ⟨s(x,y),hxy⟩).2 (Sym2.mem_mk_left x y)
    exact ((hΓ.closure_inter_V he).symm.subset ⟨hInc,(D.vertex x).property⟩).2
  symm.symm := by
    rintro x y ⟨hxy, he⟩
    exact ⟨hxy.symm, (show (⟨s(y,x),hxy.symm⟩ : G.edgeSet) = ⟨s(x,y),hxy⟩
      from Subtype.ext (Sym2.eq_swap ..)).symm ▸ he⟩

/-- A drawn subgraph retains the original edge arcs and vertex positions. -/
noncomputable def restrictToSubdrawing (hΓ : Γ.IsSubdrawing D.drawing) :
    SimpleDrawing s (D.subdrawingGraph Γ hΓ).coe := by
  let H := D.subdrawingGraph Γ hΓ
  let e : H.coe.edgeSet → G.edgeSet := fun f => ⟨Sym2.map Subtype.val f.val, by
    obtain ⟨⟨x,y⟩,hf⟩ := f
    exact H.adj_sub hf⟩
  have he (f : H.coe.edgeSet) : (D.edge (e f)).val ∈ Γ.E := by
    obtain ⟨⟨x,y⟩,hf⟩ := f
    exact (show ∃ h : G.Adj x.val y.val,
      (D.edge ⟨s(x.val,y.val),h⟩).val ∈ Γ.E from hf).choose_spec
  let point (x : H.verts) : Γ.V := ⟨(D.vertex x.val).val,x.property⟩
  let line (f : H.coe.edgeSet) : Γ.E := ⟨(D.edge (e f)).val,he f⟩
  refine { drawing := Γ
           vertex := Equiv.ofBijective point ⟨?_,?_⟩
           edge := Equiv.ofBijective line ⟨?_,?_⟩
           incident := ?_ }
  · intro x y hxy
    have h : (D.vertex x.val).val = (D.vertex y.val).val := congrArg (fun z : Γ.V => z.val) hxy
    exact Subtype.ext (D.vertex.injective (Subtype.ext h))
  · intro x
    let v := D.vertex.symm ⟨x.val,hΓ.1 x.property⟩
    have hv : (D.vertex v).val = x.val := congrArg Subtype.val (D.vertex.apply_symm_apply _)
    have hVm : (D.vertex v).val ∈ Γ.V := hv.symm ▸ x.property
    exact ⟨⟨v,hVm⟩,Subtype.ext hv⟩
  · intro f g hfg
    have hVal : (D.edge (e f)).val = (D.edge (e g)).val :=
      congrArg (fun z : Γ.E => z.val) hfg
    have h := D.edge.injective (Subtype.ext hVal)
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  · intro f
    rcases hOld : D.edge.symm ⟨f.val,hΓ.2 f.property⟩ with ⟨⟨x,y⟩,hxy⟩
    have hOld : (D.edge ⟨s(x,y),hxy⟩).val = f.val := by
      rw [← hOld]
      exact congrArg Subtype.val (D.edge.apply_symm_apply _)
    have hIn : (D.edge ⟨s(x,y),hxy⟩).val ∈ Γ.E := hOld.symm ▸ f.property
    have hAdj : H.Adj x y := ⟨hxy,hIn⟩
    let x' : H.verts := ⟨x,H.edge_vert hAdj⟩
    let y' : H.verts := ⟨y,H.edge_vert hAdj.symm⟩
    exact ⟨⟨s(x',y'),hAdj⟩,Subtype.ext hOld⟩
  · intro x f
    change (D.vertex x.val).val ∈ closure (D.edge (e f)).val ↔ x ∈ f.val
    rw [D.incident]
    change x.val ∈ Sym2.map Subtype.val f.val ↔ x ∈ f.val
    rw [Sym2.mem_map]
    exact ⟨fun ⟨y,hy,hyx⟩ => (Subtype.ext hyx : y = x) ▸ hy,
      fun hx => ⟨x,hx,rfl⟩⟩

end SimpleDrawing

namespace LiteralDrawing

variable (Q : LiteralDrawing G s) (Γ : Drawing s.Space)
  (hΓ : Γ.IsSubdrawing Q.drawing.drawing)

/-- Restrict a literal drawing and keep its ambient host vertex labels. -/
def restrictToSubdrawingVerts : Set V :=
  {x | ∃ hx : x ∈ Q.vertices, (Q.drawing.vertex ⟨x,hx⟩).val ∈ Γ.V}

noncomputable def restrictVertex :
    Q.restrictToSubdrawingVerts Γ ≃ (Q.drawing.subdrawingGraph Γ hΓ).verts where
  toFun x := ⟨⟨x.val,x.property.choose⟩,x.property.choose_spec⟩
  invFun x := ⟨x.val.val,⟨x.val.property,x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restriction of a literal drawing is again literal in the same host. -/
noncomputable def restrictToSubdrawing : LiteralDrawing G s := by
  let H := Q.drawing.subdrawingGraph Γ hΓ
  let e := Q.restrictVertex Γ hΓ
  let F := H.coe.comap e
  let iso : F ≃g H.coe := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact {
    vertices := Q.restrictToSubdrawingVerts Γ
    graph := F
    literal := fun _ _ h => Q.literal (H.adj_sub h)
    drawing := (Q.drawing.restrictToSubdrawing Γ hΓ).relabel iso }

/-- The original positions are unchanged under restriction. -/
theorem restrictToSubdrawing_point (x : (Q.restrictToSubdrawing Γ hΓ).vertices) :
    ((Q.restrictToSubdrawing Γ hΓ).drawing.vertex x).val =
      (Q.drawing.vertex (Q.restrictVertex Γ hΓ x).val).val := rfl

/-- The restricted adjacency records exactly which original labelled edges survive. -/
theorem restrictToSubdrawing_adj (x y : (Q.restrictToSubdrawing Γ hΓ).vertices) :
    (Q.restrictToSubdrawing Γ hΓ).graph.Adj x y ↔
      ∃ h : Q.graph.Adj (Q.restrictVertex Γ hΓ x).val (Q.restrictVertex Γ hΓ y).val,
        (Q.drawing.edge ⟨s((Q.restrictVertex Γ hΓ x).val,(Q.restrictVertex Γ hΓ y).val),h⟩).val ∈ Γ.E :=
  Iff.rfl

end LiteralDrawing

/-- An edge at a vertex outside all the closed zones survives simultaneous clearing. -/
theorem edge_mem_clear_zones_of_incident_outside [T2Space s.Space]
    {H : Drawing s.Space} {I : Type} {Λ : I → Set s.Space} {lam : I → ℕ}
    {z : I → Set s.Space} {d : Set s.Space → Set s.Space → ℕ}
    (hZones : ∀ i, IsLambdaZoneAround H d (lam i) (z i) (Λ i)) {e : Set s.Space}
    (he : e ∈ H.E) {x : s.Space} (hx : x ∈ closure e)
    (hOutside : ∀ i, x ∉ closure (Λ i)) :
    e ∈ (H.interSet (univ \ ⋃ i, Λ i)).E := by
  apply mem_interSet_E_iff.mpr
  refine ⟨he,fun p hp => ⟨mem_univ _,?_⟩⟩
  rintro hpΛ
  obtain ⟨i,hi⟩ := mem_iUnion.mp hpΛ
  rcases edge_subset_or_subset_compl_of_zone (hZones i) he with hin | hout
  · exact hOutside i (closure_mono hin hx)
  · exact (hout hp).2 hi

/-- Clearing actual zones preserves every host incidence outside their
closures, whenever the old literal skeleton contains those incidences. -/
theorem LiteralDrawing.incidenceOutsideFaces_cleared [T2Space s.Space]
    (Q : LiteralDrawing G s) {I : Type} {Λ : I → Set s.Space}
    {lam : I → ℕ} {z : I → Set s.Space} {d : Set s.Space → Set s.Space → ℕ}
    (hZones : ∀ i, IsLambdaZoneAround Q.drawing.drawing d (lam i) (z i) (Λ i))
    {major : Set V} (hOld : Q.IncidenceOutsideFaces major (range Λ)) :
    (Q.restrictToSubdrawing (Q.drawing.drawing.interSet (univ \ ⋃ i, Λ i))
      interSet_isSub).IncidenceOutsideFaces major (range Λ) := by
  let D := Q.drawing.drawing
  let R := D.interSet (univ \ ⋃ i, Λ i)
  let hSub : R.IsSubdrawing D := interSet_isSub
  intro x y hx hy hxy hOutside
  let u : Q.vertices := (Q.restrictVertex R hSub x).val
  have hOut : ∀ f ∈ range Λ, (Q.drawing.vertex u).val ∉ closure f := hOutside
  obtain ⟨v,hv,hAdj⟩ := hOld u y hx hy hxy hOut
  let e : Q.graph.edgeSet := ⟨s(u,v),hAdj⟩
  have he := edge_mem_clear_zones_of_incident_outside hZones (Q.drawing.edge e).property
    ((Q.drawing.incident u e).2 (Sym2.mem_mk_left u v))
    (fun i => hOut (Λ i) (mem_range_self i))
  have hvPos : (Q.drawing.vertex v).val ∈ R.V :=
    ((hSub.closure_inter_V he).symm.subset
      ⟨(Q.drawing.incident v e).2 (Sym2.mem_mk_right u v),(Q.drawing.vertex v).property⟩).2
  let w : (Q.restrictToSubdrawing R hSub).vertices :=
    ⟨v.val,⟨v.property,hvPos⟩⟩
  exact ⟨w,hv,(Q.restrictToSubdrawing_adj R hSub x w).2 ⟨hAdj,he⟩⟩

/-- A genuine cleared zone is a face of the retained drawing when the
other cleared zones have disjoint closures. -/
theorem zone_mem_regions_of_clear_zones [T2Space s.Space] [ConnectedSpace s.Space]
    {H : Drawing s.Space} {I : Type} {Λ : I → Set s.Space} {lam : I → ℕ}
    {z : I → Set s.Space} {d : Set s.Space → Set s.Space → ℕ}
    (hZones : ∀ i, IsLambdaZoneAround H d (lam i) (z i) (Λ i))
    (hDisjoint : Pairwise fun i j => Disjoint (closure (Λ i)) (closure (Λ j)))
    (i : I) : Λ i ∈ (H.interSet (univ \ ⋃ j, Λ j)).R := by
  let S := univ \ ⋃ j, Λ j
  let R := H.interSet S
  have hOpen : ∀ j, IsOpen (Λ j) := fun j => (hZones j).isOpenDisc.1
  have hClosed : IsClosed S := isClosed_univ.sdiff (isOpen_iUnion hOpen)
  have hBoundary : subBd (Λ i) ⊆ R.U := by
    apply oArc_subset_interSet_U (hZones i).isOArc_bd (hZones i).bd_subset_U
    intro p hp
    refine ⟨mem_univ _,?_⟩
    rintro hpUnion
    obtain ⟨j,hj⟩ := mem_iUnion.mp hpUnion
    by_cases hEq : i = j
    · subst j
      exact (Set.disjoint_left.mp (isOpen_disjoint_subBd_and_closure_eq (hOpen i)).1) hj hp
    · exact Set.disjoint_left.mp (hDisjoint hEq) hp.1 (subset_closure hj)
  have hInside : Λ i ⊆ univ \ R.U := by
    intro p hp
    exact ⟨mem_univ _,fun hpU => (interSet_U_subset hClosed hpU).2 (mem_iUnion.mpr ⟨i,hp⟩)⟩
  let O := (univ \ R.U) ∩ (closure (Λ i))ᶜ
  have hO : IsOpen O := (isOpen_univ.sdiff R.isClosed_U).inter isClosed_closure.isOpen_compl
  have hSeparation : univ \ R.U = Λ i ∪ O := by
    refine subset_antisymm ?_ (union_subset hInside inter_subset_left)
    intro p hp
    by_cases hpCl : p ∈ closure (Λ i)
    · rw [(isOpen_disjoint_subBd_and_closure_eq (hOpen i)).2] at hpCl
      exact Or.inl (hpCl.resolve_right fun hpBd => hp.2 (hBoundary hpBd))
    · exact Or.inr ⟨hp,hpCl⟩
  have hDis : Disjoint (Λ i) O := Set.disjoint_left.mpr fun p hp hpO => hpO.2 (subset_closure hp)
  have hDisc := (hZones i).isOpenDisc.isPathConnected
  obtain ⟨p,hp⟩ := hDisc.nonempty
  refine (mem_R_iff R).2 ⟨p,(hInside hp).2,subset_antisymm ?_ ?_⟩
  · exact hDisc.isConnected.isPreconnected.subset_connectedComponentIn hp hInside
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union (hOpen i) hO hDis
    · exact hSeparation ▸ connectedComponentIn_subset _ _
    · exact ⟨p,mem_connectedComponentIn (hInside hp),hp⟩

end Paper2.Surfaces
