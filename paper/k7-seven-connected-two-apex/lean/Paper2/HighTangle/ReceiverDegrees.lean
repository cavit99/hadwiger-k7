module

public import Paper2.HighTangle.ReceiverCut

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09 Graph

variable {V : Type}

/-- After gluing the rural part of a truncation to the receiver disc,
only the new boundary can lose neighbours. Every boundary vertex loses
at most its number of neighbours in the complementary society. -/
theorem receiver_truncation_degree_bounds [Finite V] {G : SimpleGraph V}
    (hdeg : MinDegree G 6) (K : Graph V (Sym2 V)) (U : Society V (Sym2 V))
    (hK : K ≤ Graph.ofSimpleGraph G) (hU : U.G ≤ Graph.ofSimpleGraph G)
    (cover : K.edgeSet ∪ U.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (contact : K.vertexSet ∩ U.G.vertexSet ⊆ U.Ω.bar) :
    (∀ v : K.vertexSet, v.val ∉ U.Ω.bar → 6 ≤ degree K.toSimpleGraph v) ∧
    (∀ v : K.vertexSet, ¬ 2 ≤ {w | U.G.Adj v.val w}.ncard → 5 ≤ degree K.toSimpleGraph v) := by
  classical
  have bound (v : K.vertexSet) :
      degree G v.val ≤ degree K.toSimpleGraph v + {w | U.G.Adj v.val w}.ncard := by
    let A := Subtype.val '' K.toSimpleGraph.neighborSet v
    let B := {w | U.G.Adj v.val w}
    have hN : G.neighborSet v.val ⊆ A ∪ B := by
      intro w hw
      have hlink : (Graph.ofSimpleGraph G).IsLink s(v.val, w) v.val w := by
        rw [Graph.ofSimpleGraph_isLink]
        exact ⟨rfl, hw⟩
      have e : s(v.val, w) ∈ K.edgeSet ∪ U.G.edgeSet := cover.symm ▸ hlink.edge_mem
      rcases e with e | e
      · have link := (hK.isLink_iff e).2 hlink
        have ne : v ≠ (⟨w, link.right_mem⟩ : K.vertexSet) :=
          fun h => (G.ne_of_adj hw) (congrArg Subtype.val h)
        exact Or.inl ⟨⟨w, link.right_mem⟩, ⟨ne, _, link⟩, rfl⟩
      · exact Or.inr ⟨_, (hU.isLink_iff e).2 hlink⟩
    have ca : A.ncard = degree K.toSimpleGraph v :=
      ncard_image_of_injective _ Subtype.val_injective
    rw [← ca]
    change (G.neighborSet v.val).ncard ≤ A.ncard + B.ncard
    exact (ncard_le_ncard hN).trans (ncard_union_le A B)
  constructor
  · intro v hv
    have hb : {w | U.G.Adj v.val w} = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro w ⟨_, link⟩
      exact hv (contact ⟨v.2, link.left_mem⟩)
    have h := bound v
    rw [hb, ncard_empty, Nat.add_zero] at h
    exact (hdeg v.val).trans h
  · intro v hv
    have h := (hdeg v.val).trans (bound v)
    omega

end Paper2.HighTangle
