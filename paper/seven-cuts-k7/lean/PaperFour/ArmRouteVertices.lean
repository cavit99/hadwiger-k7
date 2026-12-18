import PaperFour.ArmPacking

namespace PaperFour.ArmRouteVertices
open C21 C21.Graph Finset
open scoped Classical
theorem arm_route_vertices : ∀ (G : Graph) (A X Y rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → ∀ P : C21.Linkage.Packing H (A ∪ X ∪ Y) X Y 3, (∀ i, C21.Linkage.Trimmed (P.route i) X Y) → let M := fun i => (P.route i).walk.support.toFinset; ∀ i, ∀ z ∈ M i, z ∈ A ∨ z = (P.route i).start ∨ z = (P.route i).finish := by
  intro G A X Y rSet _ _ _ _ _ _ _ _ H _ P htrim
  dsimp only
  intro i z hz
  have hv : z ∈ (P.route i).walk.support := by
    simpa only [List.mem_toFinset] using hz
  have hu : z ∈ A ∪ X ∪ Y := P.support i z hv
  rcases Finset.mem_union.mp hu with hAX | hY
  · rcases Finset.mem_union.mp hAX with hA | hX
    · exact Or.inl hA
    · right
      left
      first
      | exact (htrim i).first z hv hX
      | exact ((htrim i).first z hv hX).symm
  · right
    right
    first
    | exact (htrim i).last z hv hY
    | exact ((htrim i).last z hv hY).symm

end PaperFour.ArmRouteVertices

#print axioms PaperFour.ArmRouteVertices.arm_route_vertices
