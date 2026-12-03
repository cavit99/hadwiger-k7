module

public import Paper2.Parameters
public import GraphMinor.Thomas.LeanDecomp
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph

variable {V : Type} [Finite V] (G : SimpleGraph V)

@[simp] theorem asHypergraph_skeleton : (asHypergraph G).skeleton = G := by
  ext u v
  constructor
  · rintro ⟨hne, e, hu, hv⟩
    change (Graph.ofSimpleGraph G).Inc e u at hu
    change (Graph.ofSimpleGraph G).Inc e v at hv
    have he : v = hu.other := hv.eq_of_isLink_of_ne_left hu.isLink_other hne.symm
    apply (Graph.ofSimpleGraph_adj_iff u v).1
    exact ⟨e, he ▸ hu.isLink_other⟩
  · intro h
    obtain ⟨e, he⟩ := (Graph.ofSimpleGraph_adj_iff u v).2 h
    exact ⟨h.ne, e, he.inc_left, he.inc_right⟩

/-- The minimum-width decomposition used to define treewidth can be replaced
by a Bellenbaum–Diestel lean decomposition at the same width bound. -/
theorem lean_of_treewidth {w : ℕ} (hw : Treewidth G ≤ w) :
    ∃ (m : ℕ) (D : Thomas.TreeDecomp G Set.univ (Fin m)), D.IsLean ∧ D.WidthLE w := by
  obtain ⟨ι, inst, T, bags, hD, hwidth⟩ :=
    GM10.exists_treeDecomposition_eq_treeWidthPlusOne (asHypergraph G)
  let D : Thomas.TreeDecomp (asHypergraph G).skeleton (asHypergraph G).vertexSet ι := {
    T := T
    isTree := hD.isTree
    bag := fun t => (bags t).vertexSet
    iUnion_bag := by
      have h := congrArg Hypergraph.vertexSet hD.biUnion_eq
      simpa [Hypergraph.biUnion] using h
    adj_mem_bag := by
      rintro u v _ _ ⟨_, e, hu, hv⟩
      obtain ⟨t, hut⟩ := hD.inc_iff.1 hu
      have hvt := (hD.inc_iff_of_edge_mem ((bags t).edge_mem_of_inc hut)).2 hv
      exact ⟨t, (bags t).vertex_mem_of_inc hut, (bags t).vertex_mem_of_inc hvt⟩
    inter_subset_bag := by
      intro a b c hp
      exact (hD.inter_le hp).vertexSet_subset }
  have hDwidth : D.WidthLE w := by
    intro t
    have ht := GM10.ncard_vertexSet_le_treeDecompWidthPlusOne bags t
    rw [hwidth] at ht
    unfold Treewidth GM10.treeWidth at hw
    change (bags t).vertexSet.ncard ≤ w + 1
    omega
  have h := Thomas.theorem_3 (asHypergraph G) D hDwidth
  change (∃ (m : ℕ) (E : Thomas.TreeDecomp (asHypergraph G).skeleton Set.univ (Fin m)),
    E.IsLean ∧ E.WidthLE w) at h
  rw [← asHypergraph_skeleton G]
  exact h

omit [Finite V] in
/-- An equal-sized first and last adhesion can be linked whenever the
intervening adhesions are at least as large. -/
theorem link_between_adhesions {ι : Type} [Fintype ι]
    (D : Thomas.TreeDecomp G Set.univ ι) (hl : D.IsLean)
    {a a' b b' : ι} {k : ℕ}
    (ha : (D.bag a' ∩ D.bag a).ncard = k) (hb : (D.bag b ∩ D.bag b').ncard = k)
    (hint : ∀ ⦃u v⦄, Thomas.OnTreePathEdge D.T a b u v →
      k ≤ (D.bag u ∩ D.bag v).ncard) :
    HasDisjointPaths G (D.bag a' ∩ D.bag a) (D.bag b ∩ D.bag b') k := by
  rcases hl a b _ _ k Set.inter_subset_right Set.inter_subset_left ha hb with hp | ⟨u, v, h, hlt⟩
  · exact hp
  · have hle := hint h
    omega

omit [Finite V] in
/-- The host order bounds the number of bags needed at a fixed width. -/
theorem order_le_bag_count {ι : Type} [Fintype ι]
    (D : Thomas.TreeDecomp G Set.univ ι) {w : ℕ} (hw : D.WidthLE w) :
    order V ≤ Fintype.card ι * (w + 1) := by
  change Nat.card V ≤ _
  rw [← Set.ncard_univ, ← D.iUnion_bag]
  exact (Set.ncard_iUnion_le_of_fintype D.bag).trans (by
    calc
      ∑ t, (D.bag t).ncard ≤ ∑ _ : ι, (w + 1) := Finset.sum_le_sum fun t _ => hw t
      _ = _ := by simp)

end Paper2
