module

public import Paper2.HighTangle.ReceiverDegrees
public import Paper2.HighTangle.ReceiverDisc

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09 Graph

variable {V : Type} {G : SimpleGraph V}

/-- The protected vertex count and planarity of the capped rural unions
force the exact cosmopolitan condition of the exterior society. -/
theorem receiver_cosmopolitan_of_capped_truncations [Finite V] {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (K : Graph V (Sym2 V)) (E : Society V (Sym2 V))
    (hK : K ≤ Graph.ofSimpleGraph G) (hE : E.G ≤ Graph.ofSimpleGraph G)
    (allV : K.vertexSet ∪ E.G.vertexSet = univ)
    (allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (separate : Disjoint K.edgeSet E.G.edgeSet) (rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
    (degree : MinDegree G 6) (k P : ℕ) (large : P ≤ K.vertexSet.ncard) (three : 3 ≤ P)
    (margin : (6 * k) ^ 2 + 6 * (6 * k) + 12 < 12 * P)
    (cap : ∀ U N, IsPlanarTruncation E U N →
      let L := subgraphUnion (Graph.ofSimpleGraph G) K N.G
      IsPlanar (addExteriorVertex L.toSimpleGraph {x | x.val ∈ U.Ω.bar})) :
    IsCosmopolitan E k := by
  classical
  intro U N truncation
  let L := subgraphUnion (Graph.ofSimpleGraph G) K N.G
  let B : Set L.vertexSet := {x | x.val ∈ U.Ω.bar}
  let W : Set L.vertexSet := {x ∈ B | 2 ≤ {y | U.G.Adj x.val y}.ncard}
  let _ : Fintype L.vertexSet := Fintype.ofFinite _
  have hcap : IsPlanar (addExteriorVertex L.toSimpleGraph B) := cap U N truncation
  obtain ⟨left, _, _, _, _, _, _, _, strict, low⟩ :=
    receiver_truncation_union_degrees degree K E U N hK hE allV allE separate rim truncation
  have size : P ≤ order L.vertexSet := by
    rw [order, Nat.card_coe_set_eq]
    exact large.trans (ncard_le_ncard left.vertexSet_mono)
  obtain ⟨d, sub, boundary⟩ := disc_drawing_of_planar_hub B hcap
  have lower : ∀ x ∈ B, x ∉ W → 5 ≤ Paper2.degree L.toSimpleGraph x :=
    fun x hx no => low x (fun h => no ⟨hx, h⟩)
  have h := receiver_cosmopolitan_count ext d B W inter_subset_left k P size margin
    (three.trans size) sub boundary strict lower hcap
  have transfer : Subtype.val '' W ⊆ {v ∈ U.Ω.bar | 2 ≤ {w | U.G.Adj v w}.ncard} := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  rw [← ncard_image_of_injective W Subtype.val_injective] at h
  exact h.trans (ncard_le_ncard transfer)

end Paper2.HighTangle
