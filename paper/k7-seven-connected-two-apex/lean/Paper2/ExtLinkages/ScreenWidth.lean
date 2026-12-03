module

public import Paper2.Basic
import GraphMinor.GM05.ConnectedBags

/-! Width lower bound for the disjoint rings and crossing paths used in
KNTW (10.1) and in the stream bound for linkage combing. The argument uses
the bag meeting theorem for pairwise touching connected subgraphs. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set SimpleGraph GraphMinor

private theorem card_le_of_hits {V : Type} [Finite V] {n : ℕ} {S : Fin n → Set V}
    {B : Set V} (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (h : ∀ i, (B ∩ S i).Nonempty) : n ≤ B.ncard := by
  classical
  choose x hx using h
  have hi : Function.Injective x := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hx i).2 (he.symm ▸ (hx j).2)
  have hcard := ncard_range_of_injective hi
  rw [Nat.card_fin] at hcard
  rw [← hcard]
  exact ncard_le_ncard (range_subset_iff.mpr fun i => (hx i).1)

/-- If two internally disjoint families of connected sets meet across all
pairs, every tree decomposition has a bag of their minimum cardinality. -/
theorem min_le_treewidth_plus_one_of_crossing_families {V : Type} [Finite V] (G : SimpleGraph V)
    {m n : ℕ} (R : Fin m → Set V) (P : Fin n → Set V)
    (hR : ∀ i, (G.induce (R i)).Connected) (hP : ∀ j, (G.induce (P j)).Connected)
    (hRd : Pairwise fun i j => Disjoint (R i) (R j))
    (hPd : Pairwise fun i j => Disjoint (P i) (P j))
    (hcross : ∀ i j, (R i ∩ P j).Nonempty) :
    min m n ≤ GM10.treeWidthPlusOne (asHypergraph G) := by
  classical
  obtain ⟨ι, hι, T, τ, hT, hτ⟩ := GM10.exists_treeDecomposition_eq_treeWidthPlusOne (asHypergraph G)
  let _ : Fintype ι := hι
  let H := SimpleGraph.toSubgraph G (le_top : G ≤ ⊤)
  let χ (i : ι) := (τ i).vertexSet
  have htd : GM05.IsTreeDecomposition H T χ := {
    isTree := hT.isTree
    iUnion_eq := by
      ext v
      exact mem_iUnion.trans hT.vertex_mem_iff.symm
    adj_mem := by
      intro x y h
      have hadj : G.Adj x y := h
      have he : s(x, y) ∈ (asHypergraph G).edgeSet := hadj
      obtain ⟨t, ht⟩ := hT.edge_mem_iff.mp he
      have hl : (Graph.ofSimpleGraph G).IsLink s(x, y) x y := by
        rw [Graph.ofSimpleGraph_isLink]
        exact ⟨rfl, he⟩
      exact ⟨t, hT.ends_subset_vertexSet_of_edge_mem ht hl.inc_left,
        hT.ends_subset_vertexSet_of_edge_mem ht hl.inc_right⟩
    inter_subset := by
      intro a b c hp
      exact (hT.inter_le hp).vertexSet_subset }
  let C (ij : Fin m × Fin n) := H.induce (R ij.1 ∪ P ij.2)
  have hCv (ij : Fin m × Fin n) : (C ij).verts = R ij.1 ∪ P ij.2 := rfl
  have hconn (ij : Fin m × Fin n) : (C ij).Connected := by
    apply (SimpleGraph.Subgraph.connected_iff').mpr
    let f : G.induce (R ij.1 ∪ P ij.2) →g (C ij).coe :=
      ⟨id, fun {x y} h => ⟨x.2, y.2, h⟩⟩
    exact (G.induce_union_connected (hR ij.1).preconnected (hP ij.2).preconnected
      (hcross ij.1 ij.2)).map f (fun x => ⟨x, rfl⟩)
  obtain ⟨t, ht⟩ := htd.exists_bag_meeting_touching C
    (fun _ => ⟨fun _ _ => mem_univ _, fun _ _ h => h.2.2⟩) hconn (by
      intro i j
      obtain ⟨x, hx, hy⟩ := hcross i.1 j.2
      exact ⟨x, Or.inl hx, x, Or.inr hy, Or.inl rfl⟩)
  have hmin : min m n ≤ (χ t).ncard := by
    by_cases hhit : ∀ i, (χ t ∩ R i).Nonempty
    · exact (min_le_left _ _).trans (card_le_of_hits hRd hhit)
    · push Not at hhit
      obtain ⟨i, hi⟩ := hhit
      refine (min_le_right _ _).trans (card_le_of_hits hPd ?_)
      intro j
      obtain ⟨x, hxt, hx⟩ := ht (i, j)
      rw [hCv] at hx
      exact ⟨x, hxt, hx.resolve_left (fun h => (not_nonempty_iff_eq_empty.mpr hi) ⟨x, hxt, h⟩)⟩
  exact hmin.trans ((GM10.ncard_vertexSet_le_treeDecompWidthPlusOne τ t).trans_eq hτ)

end Paper2.ExtLinkages
