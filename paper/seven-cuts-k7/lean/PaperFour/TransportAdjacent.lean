import PaperFour.TransportLabels
import PaperFour.TripodPartition
import PaperFour.Bundle

namespace PaperFour.TransportAdjacent
open C21 C21.Graph Finset
open scoped Classical
theorem transport_adjacent : ∀ (G : Graph) (A E W : Finset (Fin G.n)) (t s : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)), E ⊆ A → W ⊆ G.boundary A → W ⊆ G.boundary E → (Function.Injective t ∧ Function.Injective s ∧ (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) ∧ (∀ x, x ∈ G.boundary E ↔ ∃ i, s i = x) ∧ (∀ i, t i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (t i) (A \ E)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i, t i ∈ G.boundary E → M i = {t i})) → let twin := fun (U D : Finset (Fin G.n)) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∧ Y ⊆ U ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ d ∈ D, (∃ x ∈ X, G.graph.Adj d x) ∧ (∃ y ∈ Y, G.graph.Adj d y)); (∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v) → twin E (G.boundary E \ W) → ∃ X Y : Finset (Fin G.n), X ∪ Y = E ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ W → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) := by
  intro G A E W t s M hEA hWA hWE hM
  dsimp only
  intro hE htwin
  have hlabels :=
    PaperFour.TransportLabels.transport_labels G A E W t s M hEA hWA hWE hM
  obtain ⟨_, _, _, hsE, hends, _, _, _⟩ := hM
  have hsBoundary (i : Fin 7) : s i ∈ G.boundary E :=
    (hsE (s i)).mpr ⟨i, rfl⟩
  have hsM (i : Fin 7) : s i ∈ M i := (hends i).2.1
  obtain ⟨X₀, Y₀, hX₀, hY₀, hX₀ne, hY₀ne, hdisj₀, hconnX₀, hconnY₀, hd⟩ := htwin
  have hsee : ∀ x ∈ G.boundary E, ∃ y ∈ E, G.graph.Adj x y := by
    intro x hx
    obtain ⟨_, y, hy, hyx⟩ := PaperFour.Bundle.boundary_mem_iff.mp hx
    exact ⟨y, hy, hyx.symm⟩
  obtain ⟨X, Y, _, _, hcover, hXne, hYne, hdisj, hconnX, hconnY, hcross,
      hdX, hdY, hone⟩ :=
    PaperFour.TripodPartition.tripod_partition G E X₀ Y₀ hE hX₀ hY₀
      ⟨hX₀ne, hY₀ne, hdisj₀, hconnX₀, hconnY₀⟩
      (G.boundary E \ W) (G.boundary E)
      (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) hsee
  refine ⟨X, Y, hcover, hXne, hYne, hdisj, hconnX, hconnY, hcross, ?_, ?_⟩
  · intro i
    rcases hone (s i) (hsBoundary i) with hleft | hright
    · exact Or.inl ⟨s i, hsM i, hleft⟩
    · exact Or.inr ⟨s i, hsM i, hright⟩
  · intro i hi
    have hiD : s i ∈ G.boundary E \ W :=
      Finset.mem_sdiff.mpr ⟨hsBoundary i, fun hsW => hi ((hlabels i).1.mpr hsW)⟩
    exact ⟨⟨s i, hsM i, hdX (s i) hiD⟩, ⟨s i, hsM i, hdY (s i) hiD⟩⟩

end PaperFour.TransportAdjacent

#print axioms PaperFour.TransportAdjacent.transport_adjacent
