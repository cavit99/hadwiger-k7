module

public import Paper2.HighTangle.ReceiverSocietyReduction
public import Paper2.HighTangle.ReceiverTruncationCap

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM09 Graph Set SimpleGraph

/-- At a nested receiver cut, the protected size supplies the
cosmopolitan hypothesis. The almost rural case makes the host apex;
the other possible outcome is a nested society obstruction. -/
theorem receiver_reduce_protected_nested_society {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (s : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      ∀ {V S : Type} [Finite V] [TopologicalSpace S] [T2Space S] [Nonempty S]
        {G : SimpleGraph V} (_hG : IsKConnected 6 G)
        (_hS : IsClosedSurface S) (_sphere : IsSphere S)
        {K : Graph V (Sym2 V)} (E : Society V (Sym2 V)) (inside : GraphDrawing K S)
        (_hK : K ≤ Graph.ofSimpleGraph G) (_hE : E.G ≤ Graph.ofSimpleGraph G)
        (_allV : K.vertexSet ∪ E.G.vertexSet = univ)
        (_allE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
        (_apart : Disjoint K.edgeSet E.G.edgeSet) (_rim : K.vertexSet ∩ E.G.vertexSet = E.Ω.bar)
        (_strict : (K.vertexSet \ E.G.vertexSet).Nonempty)
        (A : Set S) {B : Set S} (_disc : IsClosedDisc B)
        (_insideA : inside.drawing.U ⊆ A) (_meet : A ∩ B ⊆ discBd B)
        {ν : V → S} {φ : Circle ≃ₜ discBd B}
        (_registered : ∀ v : K.vertexSet, (inside.iso.vertexEquiv v).val = ν v.val)
        (_order : AgreesWithOArcHomeo ν E.Ω (discBd B) φ)
        (P : ℕ), P ≤ K.vertexSet.ncard → 3 ≤ P →
          (6 * k) ^ 2 + 6 * (6 * k) + 12 < 12 * P → IsNestedSociety E s →
          IsKApex 1 G ∨ ∃ U N, IsPlanarTruncation E U N ∧ IsNestedSociety U s ∧
            HasSocietyObstruction U := by
  obtain ⟨k, hk, reduction⟩ := receiver_reduce_to_nested_obstruction ext s
  refine ⟨k, hk, ?_⟩
  intro V S FV tS t₂ nonempty G hG hS sphere K E inside hK hE allV allE apart rim strict A B disc
    insideA meet ν φ registered order P large three margin nested
  have cosmo := receiver_cosmopolitan_of_glued_disc ext hS sphere inside hK hE allV allE apart rim A
    disc insideA meet registered order (minDegree_of_connected hG) k P large three margin
  exact reduction hG hS sphere E inside hK hE allV allE apart rim strict A disc
    insideA meet registered order cosmo nested

end Paper2.HighTangle
