module

public import Paper2.Surfaces.GraphArguments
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

end VortexEdgePartition

end Paper2.Surfaces
