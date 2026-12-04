module

public import Paper2.Surfaces.ArrangementTorsoDrawing
public import Paper2.Surfaces.TWLiteralAssembly
public import Paper2.Surfaces.TWVortexCollar
import GraphMinor.GM11.Walks
import GraphMinor.GM14.DiscSlope

/-! Restrict the positioned torso to the arcs that lie in a collar disc.
This keeps exterior chords outside even when both ends lie on the rim. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set

namespace TWCrossingDrawing

variable {S U V : Type} [TopologicalSpace S] {G : SimpleGraph V} {H : SimpleGraph U}
  (D : TWCrossingDrawing S G)

/-- Restrict the drawing along an injective graph homomorphism. -/
private def pullback (f : H →g G) (hf : Function.Injective f) : TWCrossingDrawing S H where
  point := ⟨D.point ∘ f,D.point.injective.comp hf⟩
  line := D.line ∘ f.mapEdgeSet
  ends := fun e {_ _} he => D.ends (f.mapEdgeSet e) (congrArg (Sym2.map f) he)
  line_vertices := by
    intro e x
    change D.point (f x) ∈ D.line (f.mapEdgeSet e) ↔ x ∈ e.val
    rw [D.line_vertices]
    exact ⟨fun h => by
      obtain ⟨y,hy,he⟩ := Sym2.mem_map.mp h
      exact hf he ▸ hy,fun h => Sym2.mem_map.mpr ⟨x,h,rfl⟩⟩
  finite_crossings := by
    intro e g heg
    have hne : f.mapEdgeSet e ≠ f.mapEdgeSet g := fun h =>
      heg (Subtype.ext (Sym2.map.injective hf (congrArg Subtype.val h)))
    apply (D.finite_crossings hne).subset
    rintro p ⟨⟨he,hp⟩,⟨hg,_⟩⟩
    have h : p ∉ range D.point := by
      rintro ⟨v,rfl⟩
      have hv := (D.line_vertices (f.mapEdgeSet e) v).mp he
      obtain ⟨u,_,rfl⟩ := Sym2.mem_map.mp hv
      exact hp ⟨u,rfl⟩
    exact ⟨⟨he,h⟩,⟨hg,h⟩⟩

end TWCrossingDrawing

namespace ApexSegregation.Placed

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  {P : S.Placed ordinary s} (F : P.TorsoCrossingDrawing)

private theorem linked_closure_rim_or_inside [T2Space s.Space]
    {Γ : Set s.Space}
    (R : Drawing s.Space) (hSub : R.IsSubdrawing P.drawing.drawing) (hRim : R.U = discBd Γ)
    (f : P.Edge) (hf : closure (P.drawing.edge f).val ⊆ Γ) :
    closure (P.drawing.edge f).val ⊆ discBd Γ ∨
      closure (P.drawing.edge f).val \ {P.point (P.graph.left f).val,P.point (P.graph.right f).val}
        ⊆ discInt Γ := by
  let Q := P.drawing.drawing
  let e := (P.drawing.edge f).val
  by_cases h : closure e ⊆ discBd Γ
  · exact Or.inl h
  right
  rintro p ⟨hp,hOff⟩
  have hpV : p ∉ Q.V := by
    intro hpV
    obtain ⟨x,hx⟩ := P.drawing.vertex.surjective ⟨p,hpV⟩
    have hP : P.point x.val = p := (P.point_drawn x).trans (congrArg Subtype.val hx)
    have hV : x.val ∈ ⋃ i, S.boundary i := by
      obtain ⟨i,_,hi⟩ := (P.vertex_mem x.val).mp x.property
      exact mem_iUnion.mpr ⟨i,hi⟩
    exact hOff ((Sym2.mem_iff.mp ((P.point_mem_linked_edge_closure_iff f hV).mp
      (hP.symm ▸ hp))).imp (fun hx => hP.symm.trans (congrArg P.point hx))
      (fun hx => hP.symm.trans (congrArg P.point hx)))
  refine ⟨hf hp,?_⟩
  intro hpBd
  have hpR : p ∈ R.U := hRim.symm ▸ hpBd
  have he : e ∈ Q.E := (P.drawing.edge f).property
  have hep : p ∈ e := Q.closure_diff_V he ▸ ⟨hp,hpV⟩
  obtain ⟨g,hg,hgp⟩ := R.exists_edge_of_mem hpR (fun hp => hpV (hSub.1 hp))
  have heg := Q.edge_eq_of_mem he (hSub.2 hg) hep hgp
  exact h (by rw [heg,← hRim]; exact R.closure_subset_U hg)

namespace TorsoCrossingDrawing

/-- In the cropped torso, the distinguished society is determined by
its original vertex and edge labels. -/
def collarSociety (Γ : Set s.Space) (i : I) :
    (F.drawing.regionGraph Γ).coe.Subgraph where
  verts := {x | x.val.val ∈ (S.society i).verts}
  Adj x y := (F.drawing.regionGraph Γ).coe.Adj x y ∧ (S.society i).Adj x.val.val y.val.val
  adj_sub := And.left
  edge_vert := fun h => (S.society i).edge_vert h.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,(S.society i).symm.symm _ _ h.2⟩⟩

/-- Every retained distinguished edge is drawn inside its own disc. -/
theorem collarSociety_line_subset (Γ : Set s.Space) (i : {i : I // i ∉ ordinary})
    (e : (F.drawing.regionGraph Γ).coe.edgeSet)
    (he : e.val ∈ (F.collarSociety Γ i.val).edgeSet) :
    F.drawing.line ((F.drawing.regionGraph Γ).hom.mapEdgeSet e) ⊆ P.disc i.val := by
  obtain ⟨⟨x,y⟩,hxy⟩ := e
  have hAdj := (Subgraph.mem_edgeSet.mp he).2
  let a : (S.society i.val).verts := ⟨x.val.val,(S.society i.val).edge_vert hAdj⟩
  let b : (S.society i.val).verts := ⟨y.val.val,(S.society i.val).edge_vert
    ((S.society i.val).symm.symm _ _ hAdj)⟩
  let f : (S.society i.val).coe.edgeSet := ⟨s(a,b),hAdj⟩
  have hMap : (societyToTorso (S := S) i).mapEdgeSet f =
      (F.drawing.regionGraph Γ).hom.mapEdgeSet ⟨s(x,y),hxy⟩ := Subtype.ext rfl
  rw [← hMap,F.society_line]
  exact fun _ hp => F.society_support i (Or.inr (mem_iUnion.mpr ⟨f,hp⟩))

/-- Restricting to a collar that contains the distinguished disc keeps
the entire society with its original labels. -/
def collarSocietyIso (Γ : Set s.Space) (i : {i : I // i ∉ ordinary})
    (hIn : P.disc i.val ⊆ Γ) : (F.collarSociety Γ i.val).coe ≃g (S.society i.val).coe := by
  let U := F.drawing.regionGraph Γ
  let K := F.collarSociety Γ i.val
  let e : K.verts ≃ (S.society i.val).verts := {
    toFun := fun x => ⟨x.val.val.val,x.property⟩
    invFun := fun x =>
      let y : S.torsoVertices ordinary := societyToTorso (S := S) i x
      ⟨⟨y,hIn ((F.disc_vertices i.val y).mpr x.property)⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine ⟨e,?_⟩
  intro x y
  constructor
  · intro h
    let f : (S.society i.val).coe.edgeSet := ⟨s(e x,e y),h⟩
    let g := (societyToTorso (S := S) i).mapEdgeSet f
    have hg : F.drawing.line g ⊆ Γ := fun p hp => hIn (F.society_support i
      (Or.inr (mem_iUnion.mpr ⟨f,F.society_line i f ▸ hp⟩)))
    exact ⟨⟨g,hg,rfl⟩,h⟩
  · exact And.right

/-- Slice a placed torso along a linked-skeleton rim, keeping exactly
the original distinguished society in the interior of the collar. -/
theorem exists_vortex_collar [Finite V] [T2Space s.Space]
    (hS : IsClosedSurface s.Space) {Γ : Set s.Space} (hΓ : IsClosedDisc Γ)
    (R : Drawing s.Space) (hSub : R.IsSubdrawing P.drawing.drawing) (hRim : R.U = discBd Γ)
    (i : {i : I // i ∉ ordinary}) (hInside : P.disc i.val ⊆ Γ)
    (hOther : ∀ j ∉ ordinary, j ≠ i.val → Disjoint (P.disc j) Γ)
    (hSize : 4 ≤ (S.boundary i.val).ncard) :
    ∃ C : TWVortexCollar s.Space (F.drawing.regionGraph Γ).verts (F.drawing.regionGraph Γ).coe,
      C.disk = Γ ∧ C.vortex = P.disc i.val ∧ C.society = F.collarSociety Γ i.val ∧
      (∀ x, C.point x = F.drawing.point x.val) ∧
      (∀ e, C.line e = F.drawing.line ((F.drawing.regionGraph Γ).hom.mapEdgeSet e.val)) ∧
      (∀ e, C.line e ⊆ P.drawing.drawing.U) := by
  classical
  let U := F.drawing.regionGraph Γ
  let J := U.coe
  let K := F.collarSociety Γ i.val
  let D := F.drawing.restrict U
  let toSociety : K.coe →g (S.society i.val).coe :=
    ⟨fun x => ⟨x.val.val.val,x.property⟩,fun h => h.2⟩
  have hLocal : Function.Injective toSociety := fun _ _ h => Subtype.ext (Subtype.ext
    (Subtype.ext (congrArg (fun x : (S.society i.val).verts => x.val) h)))
  let Z := (F.society i).pullback toSociety hLocal
  have hZPoint (x : K.verts) : Z.point x = D.point x.val := by
    exact (F.society_position i (toSociety x)).symm
  have hZLine (e : K.coe.edgeSet) : Z.line e ⊆ P.disc i.val :=
    fun _ h => F.society_support i (Or.inr (mem_iUnion.mpr ⟨toSociety.mapEdgeSet e,h⟩))
  have hZR (p : s.Space) (hp : p ∈ range (F.society i).point) : p ∈ range Z.point := by
    obtain ⟨x,rfl⟩ := hp
    let y : S.torsoVertices ordinary := societyToTorso (S := S) i x
    have hY : F.drawing.point y ∈ Γ := hInside ((F.disc_vertices i.val y).mpr x.property)
    exact ⟨⟨⟨y,hY⟩,x.property⟩,rfl⟩
  have hZOpen (e : K.coe.edgeSet) : Z.line e \ range Z.point ⊆ discInt (P.disc i.val) :=
    fun _ h => F.society_open_edges i (toSociety.mapEdgeSet e) ⟨h.1,fun hp => h.2 (hZR _ hp)⟩
  let E := {e : J.edgeSet // e.val ∉ K.edgeSet}
  have hEnds (e : E) : ∃ xy : U.verts × U.verts, s(xy.1,xy.2) = e.val.val :=
    Sym2.mk_surjective e.val.val
  choose ends hEnds using hEnds
  let first (e : E) := (ends e).1
  let last (e : E) := (ends e).2
  let lift (e : E) := U.hom.mapEdgeSet e.val
  have hLabels (e : E) : Sym2.map Subtype.val (lift e).val =
      s((first e).val.val,(last e).val.val) := by
    change Sym2.map Subtype.val (Sym2.map (Subtype.val : U.verts → S.torsoVertices ordinary) e.val.val) = _
    rw [Sym2.map_map]
    exact congrArg (Sym2.map (fun x : U.verts => x.val.val)) (hEnds e).symm
  have hOrd (e : E) : ∃ f : P.Edge, F.representative (lift e) = .inl f := by
    rcases hr : F.representative (lift e) with f | ⟨j,f⟩
    · exact ⟨f,rfl⟩
    · have hLine := F.ends (lift e)
      rw [hr] at hLine
      change f.val = Sym2.map Subtype.val (lift e).val at hLine
      have hPos : f.val = s((first e).val.val,(last e).val.val) := hLine.trans (hLabels e)
      have hAdj : (S.society j.val).Adj (first e).val.val (last e).val.val :=
        Subgraph.mem_edgeSet.mp (hPos ▸ f.property)
      by_cases hji : j.val = i.val
      · have he : J.Adj (first e) (last e) := (J.mem_edgeSet.mp ((hEnds e).symm ▸ e.val.property))
        exact (e.property ((hEnds e) ▸ (show s(first e,last e) ∈ K.edgeSet from
          Subgraph.mem_edgeSet.mpr ⟨he,hji ▸ hAdj⟩))).elim
      · have hP := (F.disc_vertices j.val (first e).val).mpr ((S.society j.val).edge_vert hAdj)
        exact (Set.disjoint_left.mp (hOther j.val j.property hji) hP (first e).property).elim
  choose arc hArc using hOrd
  have hOriginal (e : E) : D.line e.val = closure (P.drawing.edge (arc e)).val :=
    F.ordinary_line (lift e) (arc e) (hArc e)
  have hArcEnds (e : E) :
      ({P.point (P.graph.left (arc e)).val,P.point (P.graph.right (arc e)).val} : Set s.Space) =
        {D.point (first e),D.point (last e)} := by
    have h := F.ends (lift e)
    rw [hArc e] at h
    change s((P.graph.left (arc e)).val,(P.graph.right (arc e)).val) =
      Sym2.map Subtype.val (lift e).val at h
    have he : s((P.graph.left (arc e)).val,(P.graph.right (arc e)).val) =
        s((first e).val.val,(last e).val.val) :=
      h.trans (hLabels e)
    have left (x : U.verts) (h : (P.graph.left (arc e)).val = x.val.val) :
        P.point (P.graph.left (arc e)).val = D.point x := by
      change _ = F.drawing.point x.val
      rw [F.boundary_position x.val (mem_iUnion.mpr ⟨P.owner (arc e),h ▸ (P.ends (arc e)).1⟩),h]
    have right (x : U.verts) (h : (P.graph.right (arc e)).val = x.val.val) :
        P.point (P.graph.right (arc e)).val = D.point x := by
      change _ = F.drawing.point x.val
      rw [F.boundary_position x.val (mem_iUnion.mpr ⟨P.owner (arc e),h ▸ (P.ends (arc e)).2⟩),h]
    rcases Sym2.eq_iff.mp he with ⟨hL,hR⟩ | ⟨hL,hR⟩
    · rw [left _ hL,right _ hR]
    · rw [left _ hL,right _ hR,pair_comm]
  have hCl (e : E) : D.line e.val ⊆ Γ := by
    apply (F.drawing.regionGraph_edge_iff Γ (lift e)).mp
    change e.val.val ∈ Sym2.map Subtype.val ⁻¹' U.edgeSet
    exact (Subgraph.edgeSet_coe (G' := U)) ▸ e.val.property
  have hTouch (e : E) : D.line e.val ∩ P.disc i.val ⊆
      {D.point (first e),D.point (last e)} := by
    rw [hOriginal,← hArcEnds]
    exact P.linked_edge_closure_meets_disc _ (fun h => i.property (h ▸ P.ordinary_owner _))
  have boundaryBd (x : S.boundary i.val) : P.point x.val ∈ discBd (P.disc i.val) := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd hS (P.disc_closed i.val),← Surface.subBd_eq_frontier]
    exact P.boundary_points i.val ⟨x.val,x.property,rfl⟩
  have hVortexOff (e : E) : Disjoint (D.line e.val) (discInt (P.disc i.val)) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hInt
    have hOwner : P.owner (arc e) ≠ i.val := fun h => i.property (h ▸ P.ordinary_owner (arc e))
    have hOn : p ∈ closure (P.drawing.edge (arc e)).val := hOriginal e ▸ hp
    obtain ⟨x,hx,rfl⟩ := P.disc_inter hOwner ⟨P.edge_inside (arc e) hOn,hInt.1⟩
    exact hInt.2 (boundaryBd ⟨x,hx.2⟩)
  have hSize' : 4 ≤ (D.point ⁻¹' discBd (P.disc i.val)).ncard := by
    let pt (x : S.boundary i.val) : U.verts := by
      let y : S.torsoVertices ordinary := ⟨x.val,S.boundary_subset_torsoVertices ordinary i.val x.property⟩
      exact ⟨y,hInside ((F.disc_vertices i.val y).mpr (S.boundary_subset i.val x.property))⟩
    let f (x : S.boundary i.val) : (D.point ⁻¹' discBd (P.disc i.val) : Set U.verts) := by
      refine ⟨pt x,?_⟩
      change F.drawing.point (pt x).val ∈ discBd (P.disc i.val)
      exact (F.boundary_position (pt x).val (mem_iUnion.mpr ⟨i.val,x.property⟩)).symm ▸ boundaryBd x
    have hInj : Function.Injective f := fun _ _ h => Subtype.ext
      (congrArg (fun x : (D.point ⁻¹' discBd (P.disc i.val) : Set U.verts) => x.val.val.val) h)
    exact hSize.trans (by simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hInj)
  have hAvoid (e : E) : D.line e.val ∩ (P.disc i.val ∪ range D.point) ⊆
      {D.point (first e),D.point (last e)} := by
    rintro p ⟨hp,hBd | ⟨x,rfl⟩⟩
    · exact hTouch e ⟨hp,hBd⟩
    · have hx := (D.line_vertices e.val x).mp hp
      rw [← hEnds e,Sym2.mem_iff] at hx
      exact hx.imp (congrArg D.point) (congrArg D.point)
  have hMeet : Pairwise fun e f : E => D.line e.val ∩ D.line f.val ⊆
      {D.point (first e),D.point (last e)} ∩ {D.point (first f),D.point (last f)} := by
    intro e f hef p hp
    have hne : arc e ≠ arc f := by
      intro he
      have hRep := (hArc e).trans ((congrArg Sum.inl he).trans (hArc f).symm)
      have hE : (lift e).val = (lift f).val := Sym2.map.injective Subtype.val_injective
        ((F.ends (lift e)).symm.trans ((congrArg P.torsoRepresentativeEnds hRep).trans (F.ends (lift f))))
      exact hef (Subtype.ext (Subtype.ext (Sym2.map.injective Subtype.val_injective hE)))
    have ha := (P.drawing.edge (arc e)).property
    have hb := (P.drawing.edge (arc f)).property
    have hpA := hOriginal e ▸ hp.1
    have hpB := hOriginal f ▸ hp.2
    have hpV : p ∈ P.drawing.drawing.V := by
      by_contra hn
      have he : p ∈ (P.drawing.edge (arc e)).val := (P.drawing.drawing.closure_diff_V ha) ▸ ⟨hpA,hn⟩
      have hf : p ∈ (P.drawing.edge (arc f)).val := (P.drawing.drawing.closure_diff_V hb) ▸ ⟨hpB,hn⟩
      have h := P.drawing.drawing.edge_eq_of_mem ha hb he hf
      exact hne (P.drawing.edge.injective (Subtype.ext h))
    obtain ⟨x,hx⟩ := P.drawing.vertex.surjective ⟨p,hpV⟩
    have hP : P.point x.val = p := (P.point_drawn x).trans (congrArg Subtype.val hx)
    obtain ⟨j,_,hj⟩ := (P.vertex_mem x.val).mp x.property
    let y : S.torsoVertices ordinary := ⟨x.val,S.boundary_subset_torsoVertices ordinary j hj⟩
    have hY : F.drawing.point y = p := (F.boundary_position y (mem_iUnion.mpr ⟨j,hj⟩)).trans hP
    let w : U.verts := ⟨y,show F.drawing.point y ∈ Γ from hY.symm ▸ hCl e hp.1⟩
    have hw : D.point w = p := hY
    exact ⟨hAvoid e ⟨hp.1,Or.inr ⟨w,hw⟩⟩,hAvoid f ⟨hp.2,Or.inr ⟨w,hw⟩⟩⟩
  let C : TWVortexCollar s.Space U.verts J := {
    disk := Γ
    disk_closed := hΓ
    vortex := P.disc i.val
    vortex_closed := P.disc_closed i.val
    vortex_inside := hInside
    society := K
    point := D.point
    point_inside := fun x => x.property
    society_vertices := Set.ext fun x => F.disc_vertices i.val x.val
    society_drawing := Z
    society_positions := hZPoint
    society_lines := hZLine
    society_open_lines := hZOpen
    vortex_size := hSize'
    first := first
    last := last
    label := fun e => (hEnds e).symm
    line := fun e => D.line e.val
    arc := fun e => D.ends e.val (hEnds e).symm
    line_inside := fun e => ⟨hCl e,by
      rw [hOriginal e,← hArcEnds e]
      exact linked_closure_rim_or_inside R hSub hRim (arc e) (hOriginal e ▸ hCl e)⟩
    line_avoid := hAvoid
    line_vortex := hVortexOff
    line_meet := hMeet }
  refine ⟨C,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro e
  change D.line e.val ⊆ P.drawing.drawing.U
  rw [hOriginal e]
  exact P.drawing.drawing.closure_subset_U (P.drawing.edge (arc e)).property

end TorsoCrossingDrawing
end ApexSegregation.Placed
end Paper2.Surfaces
