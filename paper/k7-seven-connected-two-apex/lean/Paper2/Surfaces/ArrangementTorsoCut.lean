module

public import Paper2.Surfaces.ArrangementTorsoContacts
public import Paper2.Surfaces.TWGlobalCut

/-! Pass from the cleared torso drawing to the retained induced host. -/

public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set

/-- Each retained vertex belongs to the core or is drawn inside a designated face. -/
@[expose] def VortexCutResult.VerticesInCoreOrFaces {V : Type} [Finite V] {G : SimpleGraph V}
    {T : HostTangle G} {s : SurfaceKind} {A : Set V} {a u b h : ℕ}
    (D : VortexCutResult T s A a u b h) : Prop :=
  ∀ x : D.W, x.val ∈ D.core.vertices ∨
    ∃ f ∈ D.designated, (D.embedding.vertex x).val ∈ f

namespace ApexSegregation

variable {V I J : Type} [Finite V] [Fintype J] {G : SimpleGraph V} {A : Set V}
  {T : HostTangle G} {s : SurfaceKind} [T2Space s.Space]
  (S : ApexSegregation G A I) (ordinary : Set I) (P : VortexEdgePartition (S.torso ordinary) J)

/-- The retained torso drawing restricts to the host with the same core
arcs. A path through the interior of an omitted ordinary cell compresses
to its boundary clique in the torso when bounding the host contacts. -/
theorem cutResult_of_retained_torso {k b h : ℕ}
    (hCover : ∀ x ∉ A, ∃ i, x ∈ (S.society i).verts)
    (hSmall : ∀ i ∈ ordinary, (S.boundary i).ncard ≤ 3)
    (hCut : ∀ i, ((P.cuts i).keep ∩ (P.cuts i).drop).ncard ≤ k)
    (cells : ∀ i, VortexEdgePartition.SmallCellCover (P.cuts i))
    (hSeven : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hHeight : 4 ≤ h)
    (D : SimpleDrawing s ((S.torso ordinary).induce P.retained))
    (Q : LiteralDrawing G s) (incl : Q.graph →g (S.torso ordinary).induce P.retained)
    (hLabels : ∀ x, (incl x).val.val = x.val)
    (hVertices : ∀ x, (D.vertex (incl x)).val = (Q.drawing.vertex x).val)
    (hEdges : ∀ x y (hxy : Q.graph.Adj x y),
      (D.edge ⟨s(incl x,incl y),incl.map_adj hxy⟩).val = (Q.drawing.edge ⟨s(x,y),hxy⟩).val)
    (hConn : Q.graph.Connected) (hCellular : Q.drawing.drawing.IsTwoCell)
    (τ : RespectfulTangle Q.drawing.drawing) (hOrder : h ≤ τ.order)
    (hConformal : Q.Conformal T A τ)
    (major : Set V) (hMajor : major ⊆ A) (hMajorCard : major.ncard ≤ if s = .sphere then 2 else 0)
    (designated : Set (Set s.Space)) (hFaces : designated ⊆ Q.drawing.drawing.R)
    (hFacesCard : designated.ncard ≤ b) (hOutside : Q.IncidenceOutsideFaces major designated)
    (hPosition : ∀ x : P.retained, x.val.val ∈ Q.vertices ∨
      ∃ r ∈ designated, (D.vertex x).val ∈ r) :
    ∃ C : VortexCutResult T s A (A.ncard + Fintype.card J * k)
      (291 * 2 ^ (A.ncard + Fintype.card J * k)) b h, C.VerticesInCoreOrFaces := by
  let W : Set V := Subtype.val '' P.retained
  let A' : Set V := A ∪ Subtype.val '' P.cutSet
  have hW : Q.vertices ⊆ W := fun x hx =>
    ⟨(incl ⟨x,hx⟩).val,(incl ⟨x,hx⟩).property,hLabels ⟨x,hx⟩⟩
  have hWCard : W.ncard = P.retained.ncard := ncard_image_of_injective _ Subtype.val_injective
  have hQCard : Q.drawing.drawing.V.ncard = Q.vertices.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_congr Q.drawing.vertex.symm
  have hRetained : 4 ≤ P.retained.ncard :=
    hHeight.trans (hOrder.trans (τ.tangle.order_le_ncard_vertexSet.trans
      (hQCard.symm ▸ hWCard ▸ ncard_le_ncard hW)))
  have hACard : A'.ncard ≤ A.ncard + Fintype.card J * k := by
    exact (ncard_union_le _ _).trans (Nat.add_le_add_left
      ((ncard_image_of_injective P.cutSet Subtype.val_injective).le.trans (P.cutSet_card hCut)) _)
  let f := S.hostInducedToTorso ordinary P.retained
  obtain ⟨F,hV,hE⟩ := D.exists_restriction f (S.hostInducedToTorso_injective ordinary P.retained)
  have hIncl (x : Q.vertices) : f ⟨x.val,hW x.property⟩ = incl x :=
    Subtype.ext (Subtype.ext ((S.hostInducedToTorso_label ordinary P.retained _).trans
      (hLabels x).symm))
  have hOmitted (U : Set (S.torsoVertices ordinary)) (hU : U = P.retained ∪ P.cutSet)
      (C : (delete (S.torso ordinary) U).ConnectedComponent) :
      ({x ∈ P.retained | ∃ y ∈ C.supp, (S.torso ordinary).Adj y.val x} :
        Set (S.torsoVertices ordinary)).ncard ≤ 3 := by
    subst U
    exact P.omitted_component_contact_bound cells C
  have hCount := S.host_contacts_bound_of_torso ordinary hCover hSmall P.cutSet P.retained
    (hOmitted _ (union_comm _ _)) hSeven hFree hRetained
  refine ⟨{
    A₁ := A'
    W := W
    disjoint := ?_
    apices_subset := subset_union_left
    apices_card := hACard
    embedding := F
    core := Q
    core_subset := hW
    same_vertices := fun x => (hV _).trans ((congrArg (fun y => (D.vertex y).val)
      (hIncl x)).trans (hVertices x))
    same_edges := ?_
    connected := hConn
    cellular := hCellular
    respectful := τ
    order_bound := hOrder
    conformal := hConformal
    contacts := {x ∈ W | ∃ y ∉ A' ∪ W, G.Adj x y}
    contacts_subset := fun _ hx => hx.1
    contacts_card := hCount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hACard))
    contacts_cover := fun x hx y hy hxy => ⟨hx,y,by simpa only [union_comm] using hy,hxy⟩
    major := major
    major_subset := hMajor
    major_card := hMajorCard
    designated := designated
    designated_faces := hFaces
    designated_card := hFacesCard
    incident_outside := hOutside }, ?_⟩
  · rw [disjoint_union_left]
    exact ⟨Set.disjoint_left.mpr (by
      rintro _ hx ⟨x,_,rfl⟩
      exact Set.disjoint_left.mp (S.torsoVertices_disjoint ordinary) x.property hx),
      (Set.disjoint_image_iff Subtype.val_injective).mpr P.retained_disjoint_cutSet.symm⟩
  · intro x y hxy
    let x' : W := ⟨x.val,hW x.property⟩
    let y' : W := ⟨y.val,hW y.property⟩
    let e : (G.induce W).edgeSet := ⟨s(x',y'),Q.literal hxy⟩
    have he : f.mapEdgeSet e = ⟨s(incl x,incl y),incl.map_adj hxy⟩ := by
      apply Subtype.ext
      change s(f x',f y') = _
      rw [hIncl,hIncl]
    exact (hE e).trans ((congrArg (fun a => (D.edge a).val) he).trans (hEdges x y hxy))
  · intro x
    rcases hPosition (f x) with hx | ⟨r,hr,hx⟩
    · exact Or.inl (S.hostInducedToTorso_label ordinary P.retained x ▸ hx)
    · exact Or.inr ⟨r,hr,(hV x).symm ▸ hx⟩

end ApexSegregation

end Paper2.Surfaces
