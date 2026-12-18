import PaperFour.ArmRouteVertices
import PaperFour.PackingSupport
import PaperFour.ArmTraceEnd

namespace PaperFour.ArmRouteCore
open C21 C21.Graph Finset
open scoped Classical
theorem arm_route_core : ∀ (G : Graph) (A X Y rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → ∀ P : C21.Linkage.Packing H (A ∪ X ∪ Y) X Y 3, (∀ i, C21.Linkage.Trimmed (P.route i) X Y) → Disjoint X Y → let M := fun i => (P.route i).walk.support.toFinset; ∀ i, ∃ C ⊆ A ∩ M i, C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) ∧ (∃ a ∈ C, G.graph.Adj (P.route i).start a) ∧ (∃ a ∈ C, G.graph.Adj (P.route i).finish a) := by
  intro G A X Y rSet hK hA hX hY hr hAX hAY hAdj H hH P hTrim hXY
  dsimp only
  intro i
  have hx : (P.route i).start ∈ X := P.source i
  have hy : (P.route i).finish ∈ Y := P.target i
  have hxA : (P.route i).start ∉ A := by
    intro ha
    exact Finset.disjoint_left.mp hAX ha hx
  have hyA : (P.route i).finish ∉ A := by
    intro ha
    exact Finset.disjoint_left.mp hAY ha hy
  have hne : (P.route i).start ≠ (P.route i).finish := by
    intro heq
    apply Finset.disjoint_left.mp hXY hx
    rw [heq]
    exact hy
  have hVertices :=
    PaperFour.ArmRouteVertices.arm_route_vertices G A X Y rSet
      hK hA hX hY hr hAX hAY hAdj H hH P hTrim
  have hSupport := PaperFour.PackingSupport.packing_support G (A ∪ X ∪ Y) X Y 3 H P
  dsimp only at hSupport
  obtain ⟨hEnds, _, hWithin⟩ := hSupport
  exact PaperFour.ArmTraceEnd.arm_trace_end G A (P.route i).walk.support.toFinset
    (P.route i).start (P.route i).finish H hH hxA hyA hne (hVertices i)
    (hWithin i _ (hEnds i).1 _ (hEnds i).2.1)

end PaperFour.ArmRouteCore

#print axioms PaperFour.ArmRouteCore.arm_route_core
