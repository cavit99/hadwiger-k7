import PaperFour.TransportAdjacent
import PaperFour.TransportAvoid

namespace PaperFour.TwoAdjacent
open C21 C21.Graph Finset
open scoped Classical
theorem two_adjacent : ∀ (G : Graph) (A E W : Finset (Fin G.n)) (t s : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)), E ⊆ A → W ⊆ G.boundary A → W ⊆ G.boundary E → (Function.Injective t ∧ Function.Injective s ∧ (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) ∧ (∀ x, x ∈ G.boundary E ↔ ∃ i, s i = x) ∧ (∀ i, t i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (t i) (A \ E)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i, t i ∈ G.boundary E → M i = {t i})) → let twin := fun (U D : Finset (Fin G.n)) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ d ∈ D, (∃ x ∈ X, G.graph.Adj d x) ∧ (∃ y ∈ Y, G.graph.Adj d y)); (∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v) → twin E (G.boundary E \ W) → ∃ (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)), (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ (t i ∈ W → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ A ∧ Y ⊆ A ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ W → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) := by
  intro G A E W t s M hEA hWA hWE hM
  dsimp only
  intro hE hTwin
  have hAvoid := PaperFour.TransportAvoid.transport_avoid G A E W t s M hEA hWA hWE hM
  obtain ⟨X, Y, hXY, hX, hY, hDisj, hConnX, hConnY, hEdge, hEither, hBoth⟩ :=
    PaperFour.TransportAdjacent.transport_adjacent G A E W t s M hEA hWA hWE hM hE hTwin
  have hXE : X ⊆ E := by
    intro v hv
    rw [← hXY]
    exact Finset.mem_union.mpr (Or.inl hv)
  have hYE : Y ⊆ E := by
    intro v hv
    rw [← hXY]
    exact Finset.mem_union.mpr (Or.inr hv)
  obtain ⟨_, _, _, _, hMem, hDisjM, hConnM, _⟩ := hM
  refine ⟨M, X, Y, ?_, hDisjM, hConnM, hXE.trans hEA, hYE.trans hEA,
    hX, hY, hDisj, hConnX, hConnY, hEdge, ?_, hEither, hBoth⟩
  · intro i
    exact ⟨(hMem i).1, (hAvoid i).2.1, (hAvoid i).2.2⟩
  · intro i
    constructor
    · apply Finset.disjoint_left.mpr
      intro v hv hx
      exact Finset.disjoint_left.mp (hAvoid i).1 hv (hXE hx)
    · apply Finset.disjoint_left.mpr
      intro v hv hy
      exact Finset.disjoint_left.mp (hAvoid i).1 hv (hYE hy)

end PaperFour.TwoAdjacent

#print axioms PaperFour.TwoAdjacent.two_adjacent
