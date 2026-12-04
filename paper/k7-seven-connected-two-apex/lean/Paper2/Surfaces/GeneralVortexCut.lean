module

public import Paper2.Surfaces.SurgeryOwnership
public import Paper2.Surfaces.VortexCore
public import Paper2.Surfaces.DrawingRelabel
public import GraphMinor.GM14.Defs
import GraphMinor.GM09.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-! Literal edges after the apex-neighbour localisation and contact control
inside the vortex-free replacements in Proposition 3.4. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V}

/-- The linked-cell minor is an actual clique once all its vertices lie on
its boundary.  Its root condition forces each branch to be a singleton. -/
theorem linked_cell_adj_of_verts_eq_boundary {C : G.Subgraph} {B : Set V}
    (hVerts : C.verts = B) (M : MinorModel (⊤ : SimpleGraph B) C.coe)
    (hRoot : ∀ x : B, (⟨x.val, hVerts.symm ▸ x.property⟩ : C.verts) ∈ M.bag x)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    C.Adj x y := by
  have hSingle (r : B) (u : C.verts) (hu : u ∈ M.bag r) : u.val = r.val := by
    let z : B := ⟨u.val, hVerts ▸ u.property⟩
    have hz : u ∈ M.bag z := hRoot z
    by_contra hne
    have hne' : r ≠ z := fun h => hne (congrArg Subtype.val h).symm
    exact Set.disjoint_left.mp (M.disjoint hne') hu hz
  let r : B := ⟨x,hx⟩
  let t : B := ⟨y,hy⟩
  have hrt : (⊤ : SimpleGraph B).Adj r t := fun h => hne (congrArg Subtype.val h)
  obtain ⟨u,hu,v,hv,huv⟩ := M.contact hrt
  change C.Adj u.val v.val at huv
  rwa [hSingle r u hu, hSingle t v hv] at huv

/-- The subgraphs and boundary labels of a segregation after deleting
the apices. -/
structure ApexSegregation (G : SimpleGraph V) (A : Set V) (I : Type) where
  society : I → G.Subgraph
  boundary : I → Set V
  boundary_subset : ∀ i, boundary i ⊆ (society i).verts
  verts_outside : ∀ i, Disjoint (society i).verts A
  cover : ∀ ⦃x y⦄, x ∉ A → y ∉ A → G.Adj x y → ∃ i, (society i).Adj x y
  shared : ∀ ⦃i j⦄, i ≠ j → (society i).verts ∩ (society j).verts ⊆ boundary i
  unique : ∀ ⦃i j x y⦄, (society i).Adj x y → (society j).Adj x y → i = j

namespace ApexSegregation

/-- Interpret a Graph Minors segregation as simple subgraphs with the
same vertices and edge ownership. -/
def ofGraphSegregation {A : Set V} {K : Set (GM09.Society V (Sym2 V))}
    (hK : GM14.IsGraphSegregation (GM09.deleteVertices (Graph.ofSimpleGraph G) A) K) :
    ApexSegregation G A K where
  society i := {
    verts := i.val.G.vertexSet
    Adj := i.val.G.Adj
    adj_sub := by
      rintro x y ⟨e,he⟩
      obtain ⟨heq,hmem⟩ := (Graph.ofSimpleGraph_isLink G e x y).mp
        ((hK.le i.val i.property).isLink_mono he |>.mono (GM09.deleteVertices_le _ _))
      exact (show s(x,y) ∈ G.edgeSet from heq ▸ hmem)
    edge_vert := fun ⟨_,he⟩ => he.left_mem
    symm := ⟨fun _ _ h => h.symm⟩ }
  boundary i := i.val.Ω.bar
  boundary_subset i := i.val.bar_subset
  verts_outside i := Set.disjoint_left.2 (fun _ hx hA =>
    ((hK.le i.val i.property).vertexSet_mono hx).2 hA)
  cover := by
    intro x y hx hy hxy
    let H := GM09.deleteVertices (Graph.ofSimpleGraph G) A
    have hl : H.IsLink s(x,y) x y := (GM09.deleteVertices_isLink _ _).mpr
      ⟨(Graph.ofSimpleGraph_isLink G _ _ _).mpr ⟨rfl,hxy⟩,hx,hy⟩
    have hmem := hl.edge_mem
    change s(x,y) ∈ (GM09.deleteVertices (Graph.ofSimpleGraph G) A).edgeSet at hmem
    have hLe : ∀ J ∈ (fun W : GM09.Society V (Sym2 V) => W.G) '' K, J ≤ H := by
      rintro J ⟨t,ht,rfl⟩
      exact hK.le t ht
    rw [← hK.union_eq, GM09.edgeSet_subgraphSUnion hLe] at hmem
    obtain ⟨J,⟨t,ht,rfl⟩,he⟩ := mem_iUnion₂.mp hmem
    exact ⟨⟨t,ht⟩,s(x,y),((hK.le t ht).isLink_iff he).mpr hl⟩
  shared := by
    intro i j hne x hx
    exact (hK.vertex_inter_subset i.val i.property j.val j.property
      (fun h => hne (Subtype.ext h)) hx).1
  unique := by
    rintro i j x y ⟨e,he⟩ ⟨f,hf⟩
    by_contra hne
    have heG := he.mono (hK.le i.val i.property)
    have hfG := hf.mono (hK.le j.val j.property)
    have heq : e = f := ((Graph.ofSimpleGraph_isLink G _ _ _).mp
      (heG.mono (GM09.deleteVertices_le _ _))).1.trans
        ((Graph.ofSimpleGraph_isLink G _ _ _).mp (hfG.mono (GM09.deleteVertices_le _ _))).1.symm
    exact Set.disjoint_left.mp
      (hK.edge_disjoint i.val i.property j.val j.property (fun h => hne (Subtype.ext h)))
      he.edge_mem (heq.symm ▸ hf.edge_mem)

variable {A : Set V} {I : Type} (S : ApexSegregation G A I)

/-- An ordinary cell with at most three boundary vertices has empty
interior if none of its interior vertices has a non-major apex neighbour.
The comparison set of boundary labels can include any societies. -/
theorem verts_eq_boundary_of_small_cell [Finite V] {K : Set I} {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (hSkeleton : 4 ≤ (⋃ i ∈ K, S.boundary i).ncard) (i : I)
    (hSmall : (S.boundary i).ncard ≤ 3)
    (hLocalised : ∀ x ∈ (S.society i).verts \ S.boundary i,
      ∀ a ∈ A \ major, ¬ G.Adj x a) :
    (S.society i).verts = S.boundary i := by
  let B := S.boundary i
  let X := (S.society i).verts \ B
  have hOut : (X ∪ (major ∪ B))ᶜ.Nonempty := by
    let R := ⋃ j ∈ K, S.boundary j
    have hR : 4 ≤ R.ncard := hSkeleton
    have hB : B.ncard ≤ 3 := hSmall
    obtain ⟨x,hx,hxB⟩ := not_subset.mp (show ¬ R ⊆ B from fun h => by
      have := ncard_le_ncard h
      omega)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨_,hxj⟩ := mem_iUnion.mp hj
    have hne : i ≠ j := by
      intro h
      apply hxB
      change x ∈ S.boundary i
      rwa [h]
    have hxC := S.boundary_subset j hxj
    refine ⟨x, fun h => ?_⟩
    rcases h with hxX | hxMajor | hxB'
    · exact hxB (S.shared hne ⟨hxX.1,hxC⟩)
    · exact Set.disjoint_left.mp (S.verts_outside j) hxC (hMajorA hxMajor)
    · exact hxB hxB'
  have hEmpty : X = ∅ := cell_interior_empty hConn (hSmall) hMajor hOut (by
    intro x hx y hy hxy
    have hyM : y ∉ major := fun h => hy (Or.inr (Or.inl h))
    have hyB : y ∉ B := fun h => hy (Or.inr (Or.inr h))
    by_cases hyA : y ∈ A
    · exact hLocalised x hx y ⟨hyA,hyM⟩ hxy
    · have hxA : x ∉ A := fun h => Set.disjoint_left.mp (S.verts_outside i) hx.1 h
      obtain ⟨j,hj⟩ := S.cover hxA hyA hxy
      by_cases h : i = j
      · subst j
        exact hy (Or.inl ⟨(S.society i).edge_vert ((S.society i).symm.symm _ _ hj),hyB⟩)
      · exact hx.2 (S.shared h ⟨hx.1,(S.society j).edge_vert hj⟩))
  exact Subset.antisymm (fun x hx => by
    by_contra hn
    have : x ∈ X := ⟨hx,hn⟩
    simp only [hEmpty, mem_empty_iff_false] at this) (S.boundary_subset i)

/-- Once all non-major apex neighbours have been absorbed into distinguished
societies, the surviving linked cells have no interior.  Four skeleton
vertices suffice for the vertex on the opposite side of each cut. -/
theorem verts_eq_boundary_of_localised [Finite V] {K : Set I} {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (hSkeleton : 4 ≤ (⋃ i ∈ K, S.boundary i).ncard)
    (hSmall : ∀ i ∈ K, (S.boundary i).ncard ≤ 3)
    (hLocalised : ∀ i ∈ K, ∀ x ∈ (S.society i).verts \ S.boundary i,
      ∀ a ∈ A \ major, ¬ G.Adj x a) (i : I) (hi : i ∈ K) :
    (S.society i).verts = S.boundary i :=
  S.verts_eq_boundary_of_small_cell hConn hMajor hMajorA hSkeleton i (hSmall i hi)
    (hLocalised i hi)

/-- Edges of the linked skeleton are literal after localisation.  Two
boundary vertices cannot be joined by parallel skeleton edges, since
distinct cells own distinct edges of the simple host. -/
theorem linked_skeleton_edge_ownership {K : Set I}
    (hVerts : ∀ i ∈ K, (S.society i).verts = S.boundary i)
    (hLinked : ∀ i ∈ K,
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
        ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
          (S.society i).verts) ∈ M.bag x)
    {x y : V} (hne : x ≠ y) :
    (∃ i ∈ K, x ∈ S.boundary i ∧ y ∈ S.boundary i) ↔
      ∃! i : K, (S.society i.val).Adj x y := by
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    obtain ⟨M,hM⟩ := hLinked i hi
    have he := linked_cell_adj_of_verts_eq_boundary (hVerts i hi) M hM hx hy hne
    exact ⟨⟨i,hi⟩,he, fun j hj => Subtype.ext (S.unique hj he)⟩
  · rintro ⟨i,he,_⟩
    refine ⟨i.val,i.property,?_,?_⟩
    · exact hVerts i.val i.property ▸ (S.society i.val).edge_vert he
    · exact hVerts i.val i.property ▸
        (S.society i.val).edge_vert ((S.society i.val).symm.symm _ _ he)

end ApexSegregation

namespace VortexEdgePartition

variable {I : Type} (P : VortexEdgePartition G I)

/-- Vortex-free cells have intersections only at their retained nodes,
at most three nodes per cell, and cover all edges on the kept shore. -/
structure SmallCellCover (C : LocalVortexCut G) where
  Index : Type
  cell : Index → G.Subgraph
  edges : ∀ ⦃x y⦄, x ∈ C.keep \ C.drop → y ∈ C.keep \ C.drop →
    C.inside.Adj x y → ∃ j, (cell j).Adj x y
  shared : ∀ ⦃j k⦄, j ≠ k → (cell j).verts ∩ (cell k).verts ⊆ C.nodes
  node_bound : ∀ j, (C.nodes ∩ (cell j).verts).ncard ≤ 3

/-- A component outside the retained drawing and the cut has at most three
contacts.  If there is any contact, the entire component stays in its
first kept cell, since departing that cell would visit a retained node. -/
theorem omitted_component_contact_bound [Finite V]
    (cells : ∀ i, SmallCellCover (P.cuts i))
    (C : (delete G (P.retained ∪ P.cutSet)).ConnectedComponent) :
    ({y ∈ P.retained | ∃ x ∈ C.supp, G.Adj x.val y} : Set V).ncard ≤ 3 := by
  let Y : Set V := {y ∈ P.retained | ∃ x ∈ C.supp, G.Adj x.val y}
  change Y.ncard ≤ 3
  have inInside (i : I) {x : V} (hx : x ∈ (P.cuts i).keep) :
      x ∈ (P.cuts i).inside.verts := by
    rw [← (P.cuts i).shores]
    exact Or.inl hx
  by_cases hY : Y.Nonempty
  · obtain ⟨y,hy,x,hx,hxy⟩ := hY
    obtain ⟨i,hi⟩ := P.omitted_component_with_contact C x hx ⟨y,hy⟩ hxy
    have edgeAt (u : ↥((P.retained ∪ P.cutSet)ᶜ)) (hu : u ∈ C.supp)
        {v : V} (hV : v ∈ P.retained) (he : G.Adj u.val v) :
        (P.cuts i).inside.Adj u.val v ∧ v ∈ (P.cuts i).keep \ (P.cuts i).drop := by
      obtain ⟨j,hj,_,hn,hEdge⟩ := P.omitted_contact u.property hV he
      have heq : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint hne)
          (inInside i (hi u hu).1.1) (inInside j hj.1)
      subst j
      exact ⟨hEdge,(P.cuts i).nodes_keep hn⟩
    have firstEdge := edgeAt x hx hy hxy
    obtain ⟨j,hj⟩ := (cells i).edges (hi x hx).1 firstEdge.2 firstEdge.1
    have hStay {u v : ↥((P.retained ∪ P.cutSet)ᶜ)}
        (p : (delete G (P.retained ∪ P.cutSet)).Walk u v) (hu : u ∈ C.supp)
        (hCell : u.val ∈ ((cells i).cell j).verts) :
        v.val ∈ ((cells i).cell j).verts := by
      induction p with
      | nil => exact hCell
      | @cons a b c h _ ih =>
        have hb : b ∈ C.supp := C.mem_supp_of_adj_mem_supp hu h
        have he : (P.cuts i).inside.Adj a.val b.val := by
          rcases P.edges (show G.Adj a.val b.val from h) with he | ⟨k,hk⟩
          · have hE : a.val ∈ P.exterior.verts := P.exterior.edge_vert he
            have hRet : a.val ∈ P.retained :=
              Or.inl ⟨hE,fun hz => a.property (Or.inr hz)⟩
            exact (a.property (Or.inl hRet)).elim
          · have heq : i = k := by
              by_contra hn
              exact Set.disjoint_left.mp (P.disjoint hn)
                (inInside i (hi a hu).1.1) ((P.cuts k).inside.edge_vert hk)
            exact heq.symm ▸ hk
        obtain ⟨k,hk⟩ := (cells i).edges (hi a hu).1 (hi b hb).1 he
        have heq : j = k := by
          by_contra hne
          exact (hi a hu).2.1 ((cells i).shared hne ⟨hCell,((cells i).cell k).edge_vert hk⟩)
        subst k
        exact ih hb (((cells i).cell j).edge_vert (((cells i).cell j).symm.symm _ _ hk))
    have hSub : Y ⊆ (P.cuts i).nodes ∩ ((cells i).cell j).verts := by
      rintro z ⟨hz,u,hu,huz⟩
      obtain ⟨p⟩ := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx
        |>.trans ((ConnectedComponent.mem_supp_iff _ _).mp hu).symm)
      have huCell := hStay p hx (((cells i).cell j).edge_vert hj)
      have hZ := edgeAt u hu hz huz
      obtain ⟨k,hk⟩ := (cells i).edges (hi u hu).1 hZ.2 hZ.1
      have heq : j = k := by
        by_contra hne
        exact (hi u hu).2.1 ((cells i).shared hne ⟨huCell,((cells i).cell k).edge_vert hk⟩)
      subst k
      exact ⟨(hi u hu).2.2 ⟨z,hz⟩ huz,
        ((cells i).cell j).edge_vert (((cells i).cell j).symm.symm _ _ hk)⟩
    exact (ncard_le_ncard hSub).trans ((cells i).node_bound j)
  · simp [Y, Set.not_nonempty_iff_eq_empty.mp hY]

end VortexEdgePartition

namespace VortexEdgePartition

variable {I : Type} {A₀ : Set V} (P : VortexEdgePartition (delete G A₀) I)

/-- The retained vertices, with their original labels in the host. -/
def hostRetained : Set V := Subtype.val '' P.retained

/-- The original apices together with all vertices in the local cuts. -/
def hostCut : Set V := A₀ ∪ Subtype.val '' P.cutSet

theorem hostCut_disjoint : Disjoint P.hostCut P.hostRetained := by
  refine Set.disjoint_left.2 ?_
  rintro x (hxA | hCut) ⟨y,hy,rfl⟩
  · exact y.property hxA
  · obtain ⟨v,hv,he⟩ := hCut
    exact Set.disjoint_left.mp P.retained_disjoint_cutSet hy (Subtype.ext he ▸ hv)

theorem hostCut_card [Finite V] [Fintype I] {k : ℕ}
    (h : ∀ i, ((P.cuts i).keep ∩ (P.cuts i).drop).ncard ≤ k) :
    P.hostCut.ncard ≤ A₀.ncard + Fintype.card I * k := by
  apply (ncard_union_le ..).trans
  rw [ncard_image_of_injective _ Subtype.val_injective]
  exact Nat.add_le_add_left (P.cutSet_card h) _

/-- Change back to host labels without moving points or edge arcs. -/
noncomputable def hostRetainedIso :
    (delete G A₀).induce P.retained ≃g G.induce P.hostRetained where
  toEquiv := Equiv.ofBijective
    (fun x : P.retained => (⟨x.val.val,x.val,x.property,rfl⟩ : P.hostRetained)) (by
      refine ⟨fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : P.hostRetained => x.val) e)), ?_⟩
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩)
  map_rel_iff' := Iff.rfl

/-- The omitted component graph is the same before and after restoring
the original vertex labels. -/
noncomputable def hostOmittedIso :
    delete (delete G A₀) (P.retained ∪ P.cutSet) ≃g delete G (P.hostCut ∪ P.hostRetained) where
  toEquiv :=
    { toFun := fun x => ⟨x.val.val, by
        rintro (⟨hA | ⟨y,hy,hxy⟩⟩ | ⟨y,hy,hxy⟩)
        · exact x.val.property hA
        · exact x.property (Or.inr (Subtype.ext hxy ▸ hy))
        · exact x.property (Or.inl (Subtype.ext hxy ▸ hy))⟩
      invFun := fun x =>
        let x' : ↥(A₀ᶜ) := ⟨x.val,fun h => x.property (Or.inl (Or.inl h))⟩
        ⟨x', fun h => h.elim (fun hW => x.property (Or.inr ⟨x',hW,rfl⟩))
          (fun hC => x.property (Or.inl (Or.inr ⟨x',hC,rfl⟩)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

/-- Contact counts are unchanged by apex restoration.  All such edges
are already present after deleting the original apices. -/
theorem host_omitted_component_contact_bound [Finite V]
    (cells : ∀ i, SmallCellCover (P.cuts i))
    (C : (delete G (P.hostCut ∪ P.hostRetained)).ConnectedComponent) :
    ({y ∈ P.hostRetained | ∃ x ∈ C.supp, G.Adj x.val y} : Set V).ncard ≤ 3 := by
  let e := P.hostOmittedIso
  obtain ⟨D,rfl⟩ := e.connectedComponentEquiv.surjective C
  have hSub : {y ∈ P.hostRetained |
      ∃ x ∈ (e.connectedComponentEquiv D).supp, G.Adj x.val y} ⊆
      Subtype.val '' {y ∈ P.retained | ∃ x ∈ D.supp, (delete G A₀).Adj x.val y} := by
    rintro y ⟨⟨z,hz,rfl⟩,x,hx,hxz⟩
    let x' := (D.isoEquivSupp e).symm ⟨x,hx⟩
    exact ⟨z,⟨hz,x'.val,x'.property,hxz⟩,rfl⟩
  exact (ncard_le_ncard hSub).trans (by
    rw [ncard_image_of_injective _ Subtype.val_injective]
    exact P.omitted_component_contact_bound cells D)

/-- All host vertices that touch a removed component while staying
in the glued drawing. -/
def hostContacts : Set V :=
  {x ∈ P.hostRetained | ∃ y ∉ P.hostCut ∪ P.hostRetained, G.Adj x y}

theorem hostContacts_card [Finite V] (cells : ∀ i, SmallCellCover (P.cuts i)) :
    P.hostContacts.ncard ≤
      3 * Nat.card (delete G (P.hostCut ∪ P.hostRetained)).ConnectedComponent := by
  classical
  let J := (delete G (P.hostCut ∪ P.hostRetained)).ConnectedComponent
  let : Fintype J := Fintype.ofFinite J
  let B (C : J) : Set V := {y ∈ P.hostRetained | ∃ x ∈ C.supp, G.Adj x.val y}
  have hSub : P.hostContacts ⊆ ⋃ C, B C := by
    rintro y ⟨hy,x,hx,hxy⟩
    let x' : ↥((P.hostCut ∪ P.hostRetained)ᶜ) := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨(delete G _).connectedComponentMk x',
      hy,x',ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl,hxy.symm⟩
  calc
    P.hostContacts.ncard ≤ (⋃ C, B C).ncard := ncard_le_ncard hSub
    _ ≤ ∑ C, (B C).ncard := Set.ncard_iUnion_le_of_fintype B
    _ ≤ ∑ _C : J, 3 := Finset.sum_le_sum (fun C _ => P.host_omitted_component_contact_bound cells C)
    _ = 3 * Nat.card J := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Assemble the output of the surgery from the glued drawing, the
original respectful core, and a bound on the number of omitted components. -/
theorem cutResult_of_retained [Finite V] [Fintype I]
    {T : HostTangle G} {s : SurfaceKind} {k u b h : ℕ}
    (hCuts : ∀ i, ((P.cuts i).keep ∩ (P.cuts i).drop).ncard ≤ k)
    (cells : ∀ i, SmallCellCover (P.cuts i))
    (hCount : Nat.card (delete G (P.hostCut ∪ P.hostRetained)).ConnectedComponent ≤ u)
    (D : SimpleDrawing s ((delete G A₀).induce P.retained))
    (Q : LiteralDrawing G s)
    (incl : Q.graph →g (delete G A₀).induce P.retained)
    (hLabels : ∀ x, (incl x).val.val = x.val)
    (hVertices : ∀ x, (D.vertex (incl x)).val = (Q.drawing.vertex x).val)
    (hEdges : ∀ (x y : Q.vertices) (hxy : Q.graph.Adj x y),
      (D.edge ⟨s(incl x, incl y), incl.map_adj hxy⟩).val =
        (Q.drawing.edge ⟨s(x,y),hxy⟩).val)
    (hConn : Q.graph.Connected) (hCellular : Q.drawing.drawing.IsTwoCell)
    (τ : RespectfulTangle Q.drawing.drawing) (hOrder : h ≤ τ.order)
    (hConformal : Q.Conformal T A₀ τ)
    (major : Set V) (hMajor : major ⊆ A₀) (hMajorCard : major.ncard ≤ if s = .sphere then 2 else 0)
    (designated : Set (Set s.Space)) (hFaces : designated ⊆ Q.drawing.drawing.R)
    (hFacesCard : designated.ncard ≤ b) (hOutside : Q.IncidenceOutsideFaces major designated) :
    Nonempty (VortexCutResult T s A₀ (A₀.ncard + Fintype.card I * k) (3 * u) b h) := by
  let e := P.hostRetainedIso
  let F := D.relabel e.symm
  have hSub : Q.vertices ⊆ P.hostRetained := by
    intro x hx
    exact ⟨(incl ⟨x,hx⟩).val,(incl ⟨x,hx⟩).property,hLabels ⟨x,hx⟩⟩
  have hLift (x : Q.vertices) : e.symm ⟨x.val,hSub x.property⟩ = incl x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext (hLabels x).symm
  refine ⟨{
    A₁ := P.hostCut
    W := P.hostRetained
    disjoint := P.hostCut_disjoint
    apices_subset := subset_union_left
    apices_card := P.hostCut_card hCuts
    embedding := F
    core := Q
    core_subset := hSub
    same_vertices := ?_
    same_edges := ?_
    connected := hConn
    cellular := hCellular
    respectful := τ
    order_bound := hOrder
    conformal := hConformal
    contacts := P.hostContacts
    contacts_subset := fun _ hx => hx.1
    contacts_card := (P.hostContacts_card cells).trans (Nat.mul_le_mul_left _ hCount)
    contacts_cover := ?_
    major := major
    major_subset := hMajor
    major_card := hMajorCard
    designated := designated
    designated_faces := hFaces
    designated_card := hFacesCard
    incident_outside := hOutside }⟩
  · intro x
    change (D.vertex (e.symm ⟨x.val,hSub x.property⟩)).val = _
    rw [hLift]
    exact hVertices x
  · intro x y hxy
    let a : P.hostRetained := ⟨x.val,hSub x.property⟩
    let b' : P.hostRetained := ⟨y.val,hSub y.property⟩
    change (D.edge ⟨s(e.symm a, e.symm b'), _⟩).val = _
    have ha : e.symm a = incl x := hLift x
    have hb : e.symm b' = incl y := hLift y
    rw [show (⟨s(e.symm a,e.symm b'), e.symm.map_adj_iff.mpr (Q.literal hxy)⟩ :
        ((delete G A₀).induce P.retained).edgeSet) =
      ⟨s(incl x,incl y),incl.map_adj hxy⟩ from
        Subtype.ext (congrArg₂ (fun x y => s(x,y)) ha hb)]
    exact hEdges x y hxy
  · intro x hx y hy hxy
    exact ⟨hx,y,fun h => hy (Or.symm h),hxy⟩

end VortexEdgePartition

end Paper2.Surfaces
