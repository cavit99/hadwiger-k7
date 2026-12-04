module

public import Paper2.HighTangle.ReceiverNearRural
public import Paper2.HighTangle.ReceiverCut

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.Surface GraphMinor.GM09 Graph

/-- For an exact drawn receiver cut, the society theorem reduces the
conclusion to the four obstructions in a nested planar truncation.
The nearly rural outcome makes the host apex, and the triangle
outcome contradicts its minimum degree. -/
theorem receiver_reduce_to_nested_obstruction {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) (s : ℕ) (depth : 25 ≤ s) :
    ∃ k : ℕ, 1 ≤ k ∧
      ∀ {V S : Type} [Finite V] [TopologicalSpace S] [T2Space S] [Nonempty S]
        {G : SimpleGraph V} (_hG : Paper2.IsKConnected 6 G)
        (_hS : IsClosedSurface S) (_sphere : IsSphere S)
        {K : Graph V (Sym2 V)} (E : Society V (Sym2 V)) (inside : GraphDrawing K S)
        (_hK : K ≤ Graph.ofSimpleGraph G) (_hE : E.G ≤ Graph.ofSimpleGraph G)
        (_hcoverV : V(K) ∪ V(E.G) = univ)
        (_hcoverE : K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
        (_hdis : Disjoint K.edgeSet E.G.edgeSet) (_rim : V(K) ∩ V(E.G) = E.Ω.bar)
        (_strict : (V(K) \ V(E.G)).Nonempty)
        (A : Set S) {B : Set S} (_hB : IsClosedDisc B)
        (_hinside : inside.drawing.U ⊆ A) (_hmeet : A ∩ B ⊆ discBd B)
        {ν : V → S} {φ : Circle ≃ₜ discBd B}
        (_hν : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
        (_agree : AgreesWithOArcHomeo ν E.Ω (discBd B) φ),
        IsCosmopolitan E k → IsNestedSociety E (2 * s + 1) →
        IsKApex 1 G ∨ ∃ U N, IsPlanarTruncation E U N ∧ IsNestedSociety U s ∧ HasSocietyObstruction U := by
  obtain ⟨k, hk, casesE⟩ := ext.KNTWlarge s depth
  refine ⟨k, hk, ?_⟩
  intro V S FV tS t₂ nonempty G hG hS sphere K E inside hK hE hcoverV hcoverE hdis rim strict
    A B hB hinside hmeet ν φ hν agree cosmo nest
  have hconn := receiver_cut_isKConnected 6 hG E hK hE rim hcoverV hcoverE strict
  have hsimple : E.G.Simple :=
    { not_isLoopAt := fun _ v h => by
        obtain ⟨rfl, he⟩ := hE.isLink_mono h
        exact G.loopless.irrefl v (G.mem_edgeSet.mp he)
      eq_of_isLink := fun {_ _ _ _} h h' => (h.mono hE).1.trans (h'.mono hE).1.symm }
  rcases casesE E hsimple hconn cosmo nest with near | triangle | obstruction
  · exact Or.inl (receiver_apex_of_nearly_rural_exterior hS sphere E inside hK hE hcoverV
      hcoverE hdis rim A hB hinside hmeet hν agree near)
  · obtain ⟨T, U, hT, hU, hΩ, rural⟩ := triangle
    have horder := hG.1
    have hn : 3 ≤ Paper2.order V := by omega
    exact (receiver_excludes_rural_triangle_deletion ext hn (minDegree_of_connected hG)
      hS sphere E U inside hK hE hcoverV hcoverE hdis rim A hB hinside hmeet hν agree
      T.edgeSet hT.1.1.edgeSet_mono hT.2.le hU hΩ rural).elim
  · exact Or.inr obstruction

end Paper2.HighTangle
