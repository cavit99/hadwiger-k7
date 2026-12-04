module

public import Paper2.HighTangle.ReceiverSocietyReduction
public import Paper2.HighTangle.ReceiverTruncationCap

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM09 Graph Set SimpleGraph

/-- Add the deleted vertex to an apex set of the remaining graph. -/
theorem receiver_two_apex_of_apex_deletion {V : Type} [Finite V] {G : SimpleGraph V}
    (a : V) (h : IsKApex 1 (delete G {a})) : IsTwoApex G := by
  obtain ⟨S, size, planar⟩ := h
  let A : Set V := {a} ∪ Subtype.val '' S
  have card : A.ncard ≤ 2 := by
    calc
      A.ncard ≤ ({a} : Set V).ncard + (Subtype.val '' S).ncard := ncard_union_le _ _
      _ = 1 + S.ncard := by rw [ncard_singleton, ncard_image_of_injective _ Subtype.val_injective]
      _ ≤ 2 := by omega
  refine ⟨A, card, planar.ofEmbedding ?_⟩
  let vertex (x : {v // v ∉ A}) : ↥(({a} : Set V)ᶜ) := ⟨x.val, fun ha => x.2 (Or.inl ha)⟩
  exact ⟨⟨fun x => ⟨vertex x, fun hx => x.2 (Or.inr (mem_image_of_mem _ hx))⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun z => z.val.val) eq)⟩, Iff.rfl⟩

/-- At a nested receiver cut, the protected size supplies the
cosmopolitan hypothesis. The almost rural case makes the host apex;
the other possible outcome is a nested society obstruction. -/
theorem receiver_reduce_protected_nested_society {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (s : ℕ) (depth : 25 ≤ s) :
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
          (6 * k) ^ 2 + 6 * (6 * k) + 12 < 12 * P → IsNestedSociety E (2 * s + 1) →
          IsKApex 1 G ∨ ∃ U N, IsPlanarTruncation E U N ∧ U.Ω.bar.Nonempty ∧
            IsNestedSociety U s ∧ HasSocietyObstruction U := by
  obtain ⟨k, hk, reduction⟩ := receiver_reduce_to_nested_obstruction ext s depth
  refine ⟨k, hk, ?_⟩
  intro V S FV tS t₂ nonempty G hG hS sphere K E inside hK hE allV allE apart rim strict A B disc
    insideA meet ν φ registered order P large three margin nested
  have cosmo := receiver_cosmopolitan_of_glued_disc ext hS sphere inside hK hE allV allE apart rim A
    disc insideA meet registered order (minDegree_of_connected hG) k P large three margin
  rcases reduction hG hS sphere E inside hK hE allV allE apart rim strict A disc
      insideA meet registered order cosmo nested with apex | ⟨U, N, truncate, hNest, obstruction⟩
  · exact Or.inl apex
  · have many := cosmo U N truncate
    have nonempty := (ncard_pos (Set.toFinite _)).1 ((show 0 < k by omega).trans_le many)
    exact Or.inr ⟨U, N, truncate, nonempty.mono (fun _ h => h.1), hNest, obstruction⟩

end Paper2.HighTangle
