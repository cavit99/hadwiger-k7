module

public import Paper2.Surfaces.GraphArguments
public import Paper2.Surfaces.DiscGluing
import Mathlib.Data.Set.Card.Arithmetic

/-! The vertex and edge bookkeeping of cuts inside disjoint vortex discs. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- One piece before surgery, its cut, and the vertices represented by
nodes in the retained rendition. All surviving rim vertices are nodes. -/
structure LocalVortexCut (G : SimpleGraph V) where
  inside : G.Subgraph
  rim : Set V
  keep : Set V
  drop : Set V
  shores : keep ∪ drop = inside.verts
  rim_keep : rim ⊆ keep
  separated : ∀ ⦃x y⦄, x ∈ keep \ drop → y ∈ drop \ keep → ¬ inside.Adj x y
  nodes : Set V
  nodes_keep : nodes ⊆ keep \ drop
  rim_nodes : rim \ drop ⊆ nodes

/-- Edges of the apex-deleted graph are assigned to the exterior or to a
single disc. The exterior meets a disc only at its rim vertices. -/
structure VortexEdgePartition (G : SimpleGraph V) (I : Type) where
  exterior : G.Subgraph
  cuts : I → LocalVortexCut G
  shared : ∀ i, (cuts i).inside.verts ∩ exterior.verts ⊆ (cuts i).rim
  disjoint : Pairwise fun i j => Disjoint (cuts i).inside.verts (cuts j).inside.verts
  edges : ∀ ⦃x y⦄, G.Adj x y → exterior.Adj x y ∨ ∃ i, (cuts i).inside.Adj x y
  exclusive : ∀ i ⦃x y⦄, (cuts i).inside.Adj x y → ¬ exterior.Adj x y

namespace VortexEdgePartition

variable {I : Type} (P : VortexEdgePartition G I)

def cutSet : Set V := ⋃ i, (P.cuts i).keep ∩ (P.cuts i).drop

def retained : Set V := (P.exterior.verts \ P.cutSet) ∪ ⋃ i, (P.cuts i).nodes

private theorem keep_inside (i : I) : (P.cuts i).keep ⊆ (P.cuts i).inside.verts :=
  (P.cuts i).shores ▸ subset_union_left

private theorem drop_inside (i : I) : (P.cuts i).drop ⊆ (P.cuts i).inside.verts :=
  (P.cuts i).shores ▸ subset_union_right

private theorem node_inside (i : I) : (P.cuts i).nodes ⊆ (P.cuts i).inside.verts :=
  (P.cuts i).nodes_keep.trans (sdiff_subset.trans (P.keep_inside i))

theorem cutSet_card [Finite V] [Fintype I] {k : ℕ}
    (h : ∀ i, ((P.cuts i).keep ∩ (P.cuts i).drop).ncard ≤ k) :
    P.cutSet.ncard ≤ Fintype.card I * k := by
  unfold cutSet
  exact (Set.ncard_iUnion_le_of_fintype _).trans (by
    simpa using (Finset.sum_le_sum fun i _ => h i : (∑ i : I,
      ((P.cuts i).keep ∩ (P.cuts i).drop).ncard) ≤ ∑ _i : I, k))

theorem retained_disjoint_cutSet : Disjoint P.retained P.cutSet := by
  refine Set.disjoint_left.2 ?_
  intro x hx hy
  rcases hx with ⟨_, hcut⟩ | hx
  · exact hcut hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  by_cases h : i = j
  · subst j
    exact ((P.cuts i).nodes_keep hi).2 hj.2
  · exact Set.disjoint_left.mp (P.disjoint h) (P.node_inside i hi) (P.keep_inside j hj.1)

private theorem inside_retained_iff (i : I) {x : V} (hx : x ∈ (P.cuts i).inside.verts) :
    x ∈ P.retained ↔ x ∈ (P.cuts i).nodes := by
  constructor
  · rintro (⟨hxE, hn⟩ | hN)
    · have hr := P.shared i ⟨hx, hxE⟩
      exact (P.cuts i).rim_nodes ⟨hr, fun h => hn (mem_iUnion.mpr
        ⟨i, (P.cuts i).rim_keep hr, h⟩)⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hN
      by_cases h : i = j
      · exact h.symm ▸ hj
      · exact (Set.disjoint_left.mp (P.disjoint h) hx (P.node_inside j hj)).elim
  · exact fun h => Or.inr (mem_iUnion.mpr ⟨i, h⟩)

/-- Restricting to surviving vertices preserves the edge assignment. In
particular an exterior chord with both ends on a surviving rim is still
owned by the exterior. -/
theorem retained_edge_ownership {x y : V} (hx : x ∈ P.retained) (hy : y ∈ P.retained)
    (h : G.Adj x y) :
    P.exterior.Adj x y ∨ ∃ i, (P.cuts i).inside.Adj x y ∧
      x ∈ (P.cuts i).nodes ∧ y ∈ (P.cuts i).nodes := by
  rcases P.edges h with hE | ⟨i, hi⟩
  · exact Or.inl hE
  · exact Or.inr ⟨i, hi, (P.inside_retained_iff i ((P.cuts i).inside.edge_vert hi)).mp hx,
      (P.inside_retained_iff i ((P.cuts i).inside.edge_vert
        ((P.cuts i).inside.symm.symm _ _ hi))).mp hy⟩

/-- Discarded strict shores have no edges to the retained graph. Rim
vertices in the separator are removed before taking the induced graph. -/
theorem strict_shore_no_contact (i : I) {x y : V}
    (hx : x ∈ (P.cuts i).drop \ (P.cuts i).keep) (hy : y ∈ P.retained) : ¬ G.Adj x y := by
  intro h
  have hxI := P.drop_inside i hx.1
  rcases P.edges h with he | ⟨j, hj⟩
  · exact hx.2 ((P.cuts i).rim_keep (P.shared i ⟨hxI, P.exterior.edge_vert he⟩))
  · by_cases hne : i = j
    · subst j
      have hyI := (P.cuts i).inside.edge_vert ((P.cuts i).inside.symm.symm _ _ hj)
      exact (P.cuts i).separated ((P.cuts i).nodes_keep ((P.inside_retained_iff i hyI).mp hy))
        hx ((P.cuts i).inside.symm.symm _ _ hj)
    · exact Set.disjoint_left.mp (P.disjoint hne) hxI ((P.cuts j).inside.edge_vert hj)

/-- Every contact of an omitted component with the retained drawing runs
from a retained vortex patch's non-node vertex to one of its nodes. -/
theorem omitted_contact {x y : V} (hx : x ∉ P.retained ∪ P.cutSet)
    (hy : y ∈ P.retained) (hxy : G.Adj x y) :
    ∃ i, x ∈ (P.cuts i).keep \ (P.cuts i).drop ∧ x ∉ (P.cuts i).nodes ∧
      y ∈ (P.cuts i).nodes ∧ (P.cuts i).inside.Adj x y := by
  have hcut : x ∉ P.cutSet := fun h => hx (Or.inr h)
  have hret : x ∉ P.retained := fun h => hx (Or.inl h)
  rcases P.edges hxy with hE | ⟨i,hi⟩
  · exact (hret (Or.inl ⟨P.exterior.edge_vert hE, hcut⟩)).elim
  have hInside := (P.cuts i).inside.edge_vert hi
  have hKeep : x ∈ (P.cuts i).keep := by
    rcases (P.cuts i).shores.symm ▸ hInside with hk | hd
    · exact hk
    · by_contra hn
      exact P.strict_shore_no_contact i ⟨hd,hn⟩ hy hxy
  have hDrop : x ∉ (P.cuts i).drop := fun h => hcut (mem_iUnion.mpr ⟨i,hKeep,h⟩)
  have hyI := (P.cuts i).inside.edge_vert ((P.cuts i).inside.symm.symm _ _ hi)
  exact ⟨i,⟨hKeep,hDrop⟩,fun hn => hret (Or.inr (mem_iUnion.mpr ⟨i,hn⟩)),
    (P.inside_retained_iff i hyI).mp hy,hi⟩

private theorem omitted_edge_stays_in_patch (i : I) {x y : V}
    (hx : x ∉ P.retained ∪ P.cutSet) (hy : y ∉ P.retained ∪ P.cutSet)
    (hKeep : x ∈ (P.cuts i).keep \ (P.cuts i).drop) (hxy : G.Adj x y) :
    y ∈ (P.cuts i).keep \ (P.cuts i).drop := by
  have hxInside := P.keep_inside i hKeep.1
  rcases P.edges hxy with hE | ⟨j,hj⟩
  · exact (hx (Or.inl (Or.inl ⟨P.exterior.edge_vert hE,fun he => hx (Or.inr he)⟩))).elim
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) hxInside ((P.cuts j).inside.edge_vert hj)
  subst j
  have hyInside := (P.cuts i).inside.edge_vert ((P.cuts i).inside.symm.symm _ _ hj)
  rcases (P.cuts i).shores.symm ▸ hyInside with hk | hd
  · exact ⟨hk,fun he => hy (Or.inr (mem_iUnion.mpr ⟨i,hk,he⟩))⟩
  · have hn : y ∉ (P.cuts i).keep := fun he => hy (Or.inr (mem_iUnion.mpr ⟨i,he,hd⟩))
    exact ((P.cuts i).separated hKeep ⟨hd,hn⟩ hj).elim

/-- An omitted component with a contact in the retained graph is contained
in one kept shore, and all its contacts are nodes in that same patch. -/
theorem omitted_component_with_contact
    (C : (delete G (P.retained ∪ P.cutSet)).ConnectedComponent)
    (x : ↥((P.retained ∪ P.cutSet)ᶜ)) (hx : x ∈ C.supp)
    (y : P.retained) (hxy : G.Adj x.val y.val) :
    ∃ i, ∀ v ∈ C.supp, v.val ∈ (P.cuts i).keep \ (P.cuts i).drop ∧
      v.val ∉ (P.cuts i).nodes ∧ ∀ w : P.retained, G.Adj v.val w.val →
        w.val ∈ (P.cuts i).nodes := by
  obtain ⟨i,hi,_,_,_⟩ := P.omitted_contact x.property y.property hxy
  have stays {a b : ↥((P.retained ∪ P.cutSet)ᶜ)}
      (p : (delete G (P.retained ∪ P.cutSet)).Walk a b)
      (ha : a.val ∈ (P.cuts i).keep \ (P.cuts i).drop) :
      b.val ∈ (P.cuts i).keep \ (P.cuts i).drop := by
    induction p with
    | nil => exact ha
    | @cons a b c h _ ih =>
      exact ih (P.omitted_edge_stays_in_patch i a.property b.property ha h)
  refine ⟨i,fun v hv => ?_⟩
  have he := ((ConnectedComponent.mem_supp_iff _ _).mp hx).trans
    ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm
  obtain ⟨p⟩ := ConnectedComponent.exact he
  have hKeep := stays p hi
  refine ⟨hKeep,fun h => v.property (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,h⟩))),?_⟩
  intro w hvw
  obtain ⟨j,hj,_,hw,_⟩ := P.omitted_contact v.property w.property hvw
  by_cases hij : i = j
  · exact hij.symm ▸ hw
  · exact (Set.disjoint_left.mp (P.disjoint hij) (P.keep_inside i hKeep.1)
      (P.keep_inside j hj.1)).elim

def piece : Option I → G.Subgraph
  | none => P.exterior
  | some i => (P.cuts i).inside

theorem edge_existsUnique_piece {x y : V} (he : G.Adj x y) :
    ∃! i, (P.piece i).Adj x y := by
  rcases P.edges he with hE | ⟨i,hi⟩
  · refine ⟨none,hE,?_⟩
    rintro (_ | j) hj
    · rfl
    · exact (P.exclusive j hj hE).elim
  · refine ⟨some i,hi,?_⟩
    rintro (_ | j) hj
    · exact (P.exclusive i hi hj).elim
    · congr 1
      by_contra hne
      exact Set.disjoint_left.mp (P.disjoint hne)
        ((P.cuts j).inside.edge_vert hj) ((P.cuts i).inside.edge_vert hi)

/-- Gluing patches uses the unique owner of each retained edge, even for
an exterior edge with both ends on the same surgery rim. -/
noncomputable def owner (e : (G.induce P.retained).edgeSet) : Option I :=
  Classical.choose (show ∃ i, Sym2.map Subtype.val e.val ∈ (P.piece i).edgeSet by
    obtain ⟨⟨x,y⟩,h⟩ := e
    exact (P.edge_existsUnique_piece (show G.Adj x.val y.val from h)).exists)

theorem owner_eq_iff (e : (G.induce P.retained).edgeSet) (i : Option I) :
    P.owner e = i ↔ Sym2.map Subtype.val e.val ∈ (P.piece i).edgeSet := by
  have h := Classical.choose_spec (show ∃ j, Sym2.map Subtype.val e.val ∈ (P.piece j).edgeSet by
    obtain ⟨⟨x,y⟩,h⟩ := e
    exact (P.edge_existsUnique_piece (show G.Adj x.val y.val from h)).exists)
  change Sym2.map Subtype.val e.val ∈ (P.piece (P.owner e)).edgeSet at h
  refine ⟨fun he => he ▸ h, fun he => ?_⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := e
  obtain ⟨j,_,hu⟩ := P.edge_existsUnique_piece (show G.Adj x.val y.val from hxy)
  exact (hu _ h).trans (hu _ he).symm

def patchVertices (i : Option I) : Set P.retained :=
  match i with
  | none => Subtype.val ⁻¹' P.exterior.verts
  | some j => Subtype.val ⁻¹' (P.cuts j).nodes

/-- Both endpoints of an owned retained edge belong to its patch. -/
theorem incident_in_patch (x : P.retained) (e : (G.induce P.retained).edgeSet)
    (hx : x ∈ e.val) : x ∈ P.patchVertices (P.owner e) := by
  have he := (P.owner_eq_iff e (P.owner e)).mp rfl
  have hInside : x.val ∈ (P.piece (P.owner e)).verts :=
    Subgraph.mem_verts_of_mem_edge he (Sym2.mem_map.mpr ⟨x,hx,rfl⟩)
  cases h : P.owner e with
  | none =>
    rw [h] at hInside
    exact hInside
  | some i =>
    rw [h] at hInside
    exact (P.inside_retained_iff i hInside).mp x.property

/-- Realise the surviving induced graph from the exterior drawing and the
replacement drawings, retaining the actual open arc of each owned edge. -/
theorem glue_retained [Finite V] {s : SurfaceKind} [T2Space s.Space]
    (position : P.retained ↪ s.Space) (regions : Option I → Set s.Space)
    (hRegions : Pairwise (fun i j => Disjoint (regions i) (regions j)))
    (D : ∀ i, LabelledDrawing s
      (fun (x : P.patchVertices i) (e : {e : (G.induce P.retained).edgeSet // P.owner e = i}) =>
        x.val ∈ e.val.val))
    (hPosition : ∀ i (x : P.patchVertices i), ((D i).vertex x).val = position x.val)
    (hEdges : ∀ i e, ((D i).edge e).val ⊆ regions i)
    (hVertices : ∀ i x, position x ∈ regions i → x ∈ P.patchVertices i) :
    ∃ F : SimpleDrawing s (G.induce P.retained),
      (∀ x, (F.vertex x).val = position x) ∧
      ∀ e i (he : P.owner e = i), (F.edge e).val = ((D i).edge ⟨e,he⟩).val := by
  have hLoopless (e : (G.induce P.retained).edgeSet) : ∃ x y : P.retained,
      x ≠ y ∧ x ∈ e.val ∧ y ∈ e.val := by
    obtain ⟨⟨x,y⟩,h⟩ := e
    exact ⟨x,y,(show (G.induce P.retained).Adj x y from h).ne,
      Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
  obtain ⟨F,hF,hFE⟩ := glue_owned_drawings position P.owner P.patchVertices regions
    hRegions D hPosition P.incident_in_patch hLoopless hEdges hVertices
  exact ⟨F,hF,fun e i he => by subst i; exact hFE e⟩

end VortexEdgePartition

end Paper2.Surfaces
