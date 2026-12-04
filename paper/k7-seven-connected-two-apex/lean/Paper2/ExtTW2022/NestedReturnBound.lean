module

public import Paper2.ExtTW2022.LinkageConsensus
import GraphMinor.GM05.TreeHelly
import GraphMinor.GM10.TreeWidthBasic

public section

namespace Paper2.ExtTW2022

open GraphMinor GM10 GM21 Hypergraph Set SimpleGraph

private theorem path_through_one_side {ι : Type} {T : SimpleGraph ι} {a b c d : ι}
    (h : OnTreePath T a b c) : OnTreePath T a d c ∨ OnTreePath T d b c := by
  classical
  by_cases h' : OnTreePath T a d c
  · exact Or.inl h'
  · refine Or.inr ?_
    change ¬ ∀ p : T.Walk a d, p.IsPath → c ∈ p.support at h'
    push Not at h'
    obtain ⟨p, _, hp⟩ := h'
    intro q _
    exact ((p.mem_support_append_iff q).mp (mem_support_of_onTreePath h (p.append q))).resolve_left hp

/-- The unions of the two families give a treewidth lower bound. Each
family is internally disjoint, and the triangular intersection condition
makes the connected unions pairwise intersecting. -/
theorem twice_treeWidthPlusOne_ge_of_nested_returns {α β : Type*} (G : Hypergraph α β)
    {n : ℕ} (A B : Fin n → Set α) (hSub : ∀ i, A i ∪ B i ⊆ G.vertexSet)
    (hConn : ∀ i, (G.skeleton.induce (A i ∪ B i)).Connected)
    (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hMeet : ∀ i j, i ≤ j → (A i ∩ B j).Nonempty) :
    n ≤ 2 * treeWidthPlusOne G := by
  classical
  obtain ⟨ι, _, T, W, hW, hWidth⟩ := exists_treeDecomposition_eq_treeWidthPlusOne G
  let I (i : Fin n) : Set ι := {t | ((W t).vertexSet ∩ (A i ∪ B i)).Nonempty}
  have hWalk (i : Fin n) {x y : ↥(A i ∪ B i)} (p : (G.skeleton.induce (A i ∪ B i)).Walk x y) :
      ∀ {r s t}, x.val ∈ (W r).vertexSet → y.val ∈ (W s).vertexSet → OnTreePath T r s t → t ∈ I i := by
    induction p with
    | @nil z =>
      intro r s t hx hy ht
      exact ⟨_, (hW.inter_le ht).vertexSet_subset ⟨hx, hy⟩, z.property⟩
    | @cons x y z hadj p ih =>
      intro r s t hx hz ht
      obtain ⟨_, e, hxE, hyE⟩ := (show G.skeleton.Adj x.val y.val from hadj)
      obtain ⟨u, hu⟩ := hW.edge_mem_iff.mp (G.edge_mem_of_inc hxE)
      rcases path_through_one_side (d := u) ht with ht | ht
      · exact ⟨_, (hW.inter_le ht).vertexSet_subset ⟨hx,
            hW.ends_subset_vertexSet_of_edge_mem hu hxE⟩, x.property⟩
      · exact ih (hW.ends_subset_vertexSet_of_edge_mem hu hyE) hz ht
  have hConv (i : Fin n) (r : ι) (hr : r ∈ I i) (s : ι) (hs : s ∈ I i) (t : ι)
      (ht : OnTreePath T r s t) : t ∈ I i := by
    obtain ⟨x, hxr, hx⟩ := hr
    obtain ⟨y, hys, hy⟩ := hs
    obtain ⟨p⟩ := (hConn i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact hWalk i p hxr hys ht
  have hPair (i j : Fin n) : (I i ∩ I j).Nonempty := by
    rcases le_total i j with h | h
    · obtain ⟨x, hxi, hxj⟩ := hMeet i j h
      obtain ⟨t, ht⟩ := hW.vertex_mem_iff.mp (hSub i (Or.inl hxi))
      exact ⟨t, ⟨x, ht, Or.inl hxi⟩, ⟨x, ht, Or.inr hxj⟩⟩
    · obtain ⟨x, hxj, hxi⟩ := hMeet j i h
      obtain ⟨t, ht⟩ := hW.vertex_mem_iff.mp (hSub i (Or.inr hxi))
      exact ⟨t, ⟨x, ht, Or.inr hxi⟩, ⟨x, ht, Or.inl hxj⟩⟩
  obtain ⟨t, ht⟩ := GM05.tree_helly hW.isTree I hConv hPair
  choose f hf using ht
  let g (i : Fin n) : (W t).vertexSet × Fin 2 :=
    (⟨f i, (hf i).1⟩, if f i ∈ A i then 0 else 1)
  have hg : Function.Injective g := by
    intro i j he
    by_contra hij
    have hv : f i = f j := congrArg (fun w => w.1.val) he
    have hTag := congrArg Prod.snd he
    by_cases hi : f i ∈ A i <;> by_cases hj : f j ∈ A j
    · exact Set.disjoint_left.mp (hA hij) hi (hv.symm ▸ hj)
    · simp [g, hi, hj] at hTag
    · simp [g, hi, hj] at hTag
    · exact Set.disjoint_left.mp (hB hij) ((hf i).2.resolve_left hi) (hv.symm ▸ (hf j).2.resolve_left hj)
  have : Finite (W t).vertexSet := (W t).vertexSet_finite.to_subtype
  have hc := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fin, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin, mul_comm] at hc
  rw [← hWidth]
  exact hc.trans (Nat.mul_le_mul_left _ (ncard_vertexSet_le_treeDecompWidthPlusOne W t))

/-- The graph-theoretic bound on the number of nested returns once the
return paths and cycle sections have the triangular intersection pattern. -/
theorem bounded_nested_returns_of_minimum_disagreement (p : ℕ) :
    ∃ k : ℕ, ∀ {α β : Type} {G L F : Hypergraph α β}, G.IsGraph →
      IsPLinkage G L p → IsLinkage G F → G = L ∪ F →
      (∀ y ∈ G.vertexSet \ L.vertexSet, ∃ z ∈ L.vertexSet, F.skeleton.Reachable y z) →
      (∀ Q, IsLinkage G Q → linkagePattern Q = linkagePattern L →
        (L.edgeSet \ F.edgeSet).ncard ≤ (Q.edgeSet \ F.edgeSet).ncard) →
      ∀ {n : ℕ} (A B : Fin n → Set α), (∀ i, A i ∪ B i ⊆ G.vertexSet) →
      (∀ i, (G.skeleton.induce (A i ∪ B i)).Connected) →
      (Pairwise fun i j => Disjoint (A i) (A j)) →
      (Pairwise fun i j => Disjoint (B i) (B j)) →
      (∀ i j, i ≤ j → (A i ∩ B j).Nonempty) → n ≤ k := by
  obtain ⟨w, hw⟩ := treeWidthPlusOne_le_of_minimum_disagreement_on_path_family p
  refine ⟨2 * (w + 1), ?_⟩
  intro α β G L F hG hL hF hCover hReach hMin n A B hSub hConn hA hB hMeet
  exact (twice_treeWidthPlusOne_ge_of_nested_returns G A B hSub hConn hA hB hMeet).trans
    (Nat.mul_le_mul_left _ (hw hG hL hF hCover hReach hMin))

end Paper2.ExtTW2022
