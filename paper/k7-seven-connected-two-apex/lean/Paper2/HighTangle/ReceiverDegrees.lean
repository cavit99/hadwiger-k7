module

public import Paper2.HighTangle.ReceiverCut
import GraphMinor.GM09.Basic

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

/-- In every planar truncation of an exact receiver cut, the union of
the receiver disc and the rural neighbourhood meets the remaining
society precisely on its boundary. The original degree bounds therefore
apply to this union with the actual truncated neighbours. -/
theorem receiver_truncation_union_degrees [Finite V] {G : SimpleGraph V}
    (hdeg : MinDegree G 6) (K : Graph V (Sym2 V)) (E U : Society V (Sym2 V))
    (N : Neighborhood V (Sym2 V))
    (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (allV : K.vertexSet ∪ E.G.vertexSet = univ)
    (allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (separate : Disjoint K.edgeSet E.G.edgeSet) (rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
    (truncation : IsPlanarTruncation E U N) :
    let L := subgraphUnion (Graph.ofSimpleGraph G) K N.G
    K ≤ L ∧ N.G ≤ L ∧ L ≤ Graph.ofSimpleGraph G ∧
    Disjoint K.edgeSet N.G.edgeSet ∧ K.vertexSet ∩ N.G.vertexSet = N.Ω.bar ∧
    L.vertexSet ∩ U.G.vertexSet = U.Ω.bar ∧ L.vertexSet ∪ U.G.vertexSet = univ ∧
    L.edgeSet ∪ U.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧
    (∀ x : L.vertexSet, x.val ∉ U.Ω.bar → 6 ≤ degree L.toSimpleGraph x) ∧
    (∀ x : L.vertexSet, ¬ 2 ≤ {w | U.G.Adj x.val w}.ncard → 5 ≤ degree L.toSimpleGraph x) := by
  intro L
  obtain ⟨uE, nE, union, order, _, otherRim, _⟩ := truncation
  have nHost := nE.trans hE
  have uHost := uE.trans hE
  have left := le_subgraphUnion_left hK nHost
  have right := le_subgraphUnion_right hK nHost
  have host := subgraphUnion_le hK nHost
  have edgeDisjoint := separate.mono_right nE.edgeSet_mono
  have outer : K.vertexSet ∩ N.G.vertexSet = N.Ω.bar := by
    refine subset_antisymm ?_ ?_
    · rw [order, ← rim]
      exact inter_subset_inter_right _ nE.vertexSet_mono
    · intro x hx
      have hxK := (show x ∈ K.vertexSet ∩ E.G.vertexSet from rim.symm ▸ order ▸ hx).1
      exact ⟨hxK, N.bar_subset hx⟩
  have lV : L.vertexSet = K.vertexSet ∪ N.G.vertexSet := vertexSet_subgraphUnion ..
  have lE : L.edgeSet = K.edgeSet ∪ N.G.edgeSet := edgeSet_subgraphUnion hK nHost
  have inner : L.vertexSet ∩ U.G.vertexSet = U.Ω.bar := by
    rw [← otherRim, inter_comm U.G.vertexSet N.G.vertexSet, lV]
    apply subset_antisymm
    · rintro x ⟨hx | hx, hu⟩
      · exact ⟨N.bar_subset (order.symm ▸ (rim ▸
          (show x ∈ K.vertexSet ∩ E.G.vertexSet from ⟨hx, uE.vertexSet_mono hu⟩))), hu⟩
      · exact ⟨hx, hu⟩
    · rintro x ⟨hx, hu⟩
      exact ⟨Or.inr hx, hu⟩
  have remainV : L.vertexSet ∪ U.G.vertexSet = univ := by
    rw [lV, union_assoc, union_comm N.G.vertexSet, ← vertexSet_subgraphUnion E.G, union, allV]
  have remainE : L.edgeSet ∪ U.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet := by
    rw [lE, union_assoc, union_comm N.G.edgeSet, ← edgeSet_subgraphUnion uE nE, union, allE]
  have ⟨strict, low⟩ := receiver_truncation_degree_bounds hdeg L U host uHost remainE inner.subset
  exact ⟨left, right, host, edgeDisjoint, outer, inner, remainV, remainE, strict, low⟩

end Paper2.HighTangle
