module

public import Paper2.Surfaces.ArrangementTorsoDrawing
public import Paper2.Surfaces.TWLiteralAssembly
import GraphMinor.GM11.Walks
import GraphMinor.GM14.DiscSlope
import GraphMinor.Surface.DiscGrow
import GraphMinor.Surface.PlaneOrientation

/-! Whole arc ownership at literal rims and the simple exterior of
the positioned torso. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation.Placed.TorsoCrossingDrawing

open GraphMinor Surface SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  {P : S.Placed ordinary s} (F : P.TorsoCrossingDrawing)

private theorem line_subset_owner_disc {e : (S.torso ordinary).edgeSet}
    {i : {i : I // i ∉ ordinary}} {f : (S.society i.val).edgeSet}
    (he : F.representative e = .inr ⟨i,f⟩) : F.drawing.line e ⊆ P.disc i.val := by
  have hf : f.val ∈ Sym2.map (Subtype.val : (S.society i.val).verts → V) '' (S.society i.val).coe.edgeSet :=
    Eq.mpr (congrArg (fun t : Set (Sym2 V) => f.val ∈ t) (Subgraph.image_coe_edgeSet_coe _)) f.property
  obtain ⟨g,hg,hfg⟩ := hf
  let k : (S.society i.val).coe.edgeSet := ⟨g,hg⟩
  have hMap : (societyToTorso (S := S) i).mapEdgeSet k = e := by
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    change Sym2.map Subtype.val (Sym2.map (societyToTorso (S := S) i) g) = Sym2.map Subtype.val e.val
    rw [Sym2.map_map]
    exact hfg.trans ((congrArg P.torsoRepresentativeEnds he).symm.trans (F.ends e))
  rw [← hMap,F.society_line]
  exact fun _ h => F.society_support i (Or.inr (mem_iUnion.mpr ⟨k,h⟩))

private theorem linked_closure_side [T2Space s.Space] (hS : IsClosedSurface s.Space)
    {Γ : Set s.Space} (hΓ : IsClosedDisc Γ)
    (R : Drawing s.Space) (hSub : R.IsSubdrawing P.drawing.drawing) (hRim : R.U = discBd Γ)
    (f : P.Edge) :
    closure (P.drawing.edge f).val ⊆ Γ ∨ Disjoint (closure (P.drawing.edge f).val) (discInt Γ) := by
  let Q := P.drawing.drawing
  let e := (P.drawing.edge f).val
  have he : e ∈ Q.E := (P.drawing.edge f).property
  by_cases h : ∃ p ∈ e, p ∈ discBd Γ
  · obtain ⟨p,hpe,hpR⟩ := h
    have hpV : p ∉ Q.V := (he.2.1 hpe).2
    obtain ⟨g,hg,hpg⟩ := R.exists_edge_of_mem (hRim.symm ▸ hpR) (fun hv => hpV (hSub.1 hv))
    have heg := Q.edge_eq_of_mem he (hSub.2 hg) hpe hpg
    left
    change closure e ⊆ Γ
    rw [heg]
    exact (R.closure_subset_U hg).trans (hRim.symm ▸ discBd_subset Γ)
  · have hDis : Disjoint e (discBd Γ) := Set.disjoint_left.mpr fun p hp hBd => h ⟨p,hp,hBd⟩
    have hMan : ∀ x : s.Space, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
    have hPath : IsPathConnected e := he.2.2.1
    rcases hΓ.side hMan hPath.isConnected.isPreconnected hDis with hIn | hOut
    · exact Or.inl (closure_minimal (hIn.trans (discInt_subset Γ)) hΓ.isClosed)
    · have hComp : e ⊆ (discInt Γ)ᶜ := fun _ hp hInt => Set.disjoint_left.mp hOut hp hInt.1
      exact Or.inr (Set.disjoint_left.mpr fun p hp hInt =>
        (closure_minimal hComp (hΓ.isOpen_discInt hMan).isClosed_compl) hp hInt)

/-- If a literal rim misses the interiors of distinguished societies,
each torso edge lies wholly in the crop or misses its strict interior. -/
theorem line_side_of_linked_rim [T2Space s.Space] (hS : IsClosedSurface s.Space)
    {Γ : Set s.Space} (hΓ : IsClosedDisc Γ)
    (R : Drawing s.Space) (hSub : R.IsSubdrawing P.drawing.drawing) (hRim : R.U = discBd Γ)
    (hSociety : ∀ i ∉ ordinary, P.disc i ⊆ Γ ∨ Disjoint (P.disc i) (discInt Γ))
    (e : (S.torso ordinary).edgeSet) :
    F.drawing.line e ⊆ Γ ∨ Disjoint (F.drawing.line e) (discInt Γ) := by
  rcases he : F.representative e with f | ⟨i,f⟩
  · rw [F.ordinary_line e f he]
    exact linked_closure_side hS hΓ R hSub hRim f
  · rcases hSociety i.val i.property with hIn | hOut
    · exact Or.inl ((F.line_subset_owner_disc he).trans hIn)
    · exact Or.inr (hOut.mono_left (F.line_subset_owner_disc he))

/-- A distinguished disc can itself be a crop. Other society discs
and ordinary arcs meet it only at boundary labels. -/
theorem line_side_of_distinguished_disc [T2Space s.Space] (hS : IsClosedSurface s.Space)
    (i : {i : I // i ∉ ordinary}) (e : (S.torso ordinary).edgeSet) :
    F.drawing.line e ⊆ P.disc i.val ∨ Disjoint (F.drawing.line e) (discInt (P.disc i.val)) := by
  have hNo (j : I) (hne : j ≠ i.val) : Disjoint (P.disc j) (discInt (P.disc i.val)) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hInt
    obtain ⟨x,hx,rfl⟩ := P.disc_inter hne ⟨hp,hInt.1⟩
    apply hInt.2
    rw [← GM14.IsClosedDisc.frontier_eq_discBd hS (P.disc_closed i.val),← Surface.subBd_eq_frontier]
    exact P.boundary_points i.val ⟨x,hx.2,rfl⟩
  rcases he : F.representative e with f | ⟨j,f⟩
  · rw [F.ordinary_line e f he]
    exact Or.inr ((hNo (P.owner f) (fun h => i.property (h ▸ P.ordinary_owner f))).mono_left
      (P.edge_inside f))
  · by_cases h : j.val = i.val
    · exact Or.inl (h ▸ F.line_subset_owner_disc he)
    · exact Or.inr ((hNo j.val h).mono_left (F.line_subset_owner_disc he))

/-- After every distinguished disc is assigned to a crop, the exterior
consists of ordinary arcs, with no intersections off the vertices. -/
theorem exterior_open_arcs_disjoint {J : Type} (disk : J → Set s.Space)
    (hCovers : ∀ i ∉ ordinary, ∃ j, P.disc i ⊆ disk j) :
    Pairwise fun e f : (F.drawing.literalExterior disk).coe.edgeSet =>
      Disjoint (F.drawing.line ((F.drawing.literalExterior disk).hom.mapEdgeSet e) \ range F.drawing.point)
        (F.drawing.line ((F.drawing.literalExterior disk).hom.mapEdgeSet f) \ range F.drawing.point) := by
  classical
  let X := F.drawing.literalExterior disk
  let edge (e : X.coe.edgeSet) := X.hom.mapEdgeSet e
  have hOutside (e : X.coe.edgeSet) (j : J) : ¬ F.drawing.line (edge e) ⊆ disk j := by
    obtain ⟨⟨x,y⟩,he⟩ := e
    exact fun h => he.2 j ⟨edge ⟨s(x,y),he⟩,h,rfl⟩
  have hOrdinary (e : X.coe.edgeSet) : ∃ f : P.Edge, F.representative (edge e) = .inl f := by
    rcases he : F.representative (edge e) with f | ⟨i,f⟩
    · exact ⟨f,rfl⟩
    · obtain ⟨j,hj⟩ := hCovers i.val i.property
      exact (hOutside e j ((F.line_subset_owner_disc he).trans hj)).elim
  choose rep hRep using hOrdinary
  have hRange : P.drawing.drawing.V ⊆ range F.drawing.point := by
    intro p hp
    obtain ⟨x,hx⟩ := P.drawing.vertex.surjective ⟨p,hp⟩
    obtain ⟨i,_,hi⟩ := (P.vertex_mem x.val).mp x.property
    let y : S.torsoVertices ordinary := ⟨x.val,S.boundary_subset_torsoVertices ordinary i hi⟩
    exact ⟨y,(F.boundary_position y (mem_iUnion.mpr ⟨i,hi⟩)).trans
      ((P.point_drawn x).trans (congrArg Subtype.val hx))⟩
  intro e f he
  have hne : rep e ≠ rep f := by
    intro h
    have heq := (hRep e).trans ((congrArg Sum.inl h).trans (hRep f).symm)
    have hEF : (edge e).val = (edge f).val := Sym2.map.injective Subtype.val_injective
      ((F.ends (edge e)).symm.trans ((congrArg P.torsoRepresentativeEnds heq).trans (F.ends (edge f))))
    exact he (Subtype.ext (Sym2.map.injective Subtype.val_injective hEF))
  rw [F.ordinary_line _ _ (hRep e),F.ordinary_line _ _ (hRep f)]
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  have hpV : p ∉ P.drawing.drawing.V := fun h => hp.2 (hRange h)
  have ha := (P.drawing.edge (rep e)).property
  have hb := (P.drawing.edge (rep f)).property
  have hpA : p ∈ (P.drawing.edge (rep e)).val :=
    P.drawing.drawing.closure_diff_V ha ▸ ⟨hp.1,hpV⟩
  have hpB : p ∈ (P.drawing.edge (rep f)).val :=
    P.drawing.drawing.closure_diff_V hb ▸ ⟨hq.1,hpV⟩
  exact hne (P.drawing.edge.injective (Subtype.ext (P.drawing.drawing.edge_eq_of_mem ha hb hpA hpB)))

end Paper2.Surfaces.ApexSegregation.Placed.TorsoCrossingDrawing
