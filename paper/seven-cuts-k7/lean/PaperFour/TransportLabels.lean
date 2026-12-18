import PaperFour

namespace PaperFour.TransportLabels
open C21 C21.Graph Finset
open scoped Classical
theorem transport_labels : ∀ (G : Graph) (A E W : Finset (Fin G.n)) (t s : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)), E ⊆ A → W ⊆ G.boundary A → W ⊆ G.boundary E → (Function.Injective t ∧ Function.Injective s ∧ (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) ∧ (∀ x, x ∈ G.boundary E ↔ ∃ i, s i = x) ∧ (∀ i, t i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (t i) (A \ E)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i, t i ∈ G.boundary E → M i = {t i})) → ∀ i, (t i ∈ W ↔ s i ∈ W) ∧ (t i ∈ W → t i = s i) := by
  classical
  intro G A E W t s M _ hWA hWE h i
  rcases h with ⟨_, _, ht, _, hM, hd, _, hf⟩
  have hfixed : t i ∈ W → t i = s i := by
    intro hi
    have hs : s i ∈ M i := (hM i).2.1
    rw [hf i (hWE hi)] at hs
    exact (Finset.mem_singleton.mp hs).symm
  refine ⟨⟨?_, ?_⟩, hfixed⟩
  · intro hi
    rw [← hfixed hi]
    exact hi
  · intro hi
    obtain ⟨j, hj⟩ := (ht (s i)).mp (hWA hi)
    have hmj : s i ∈ M j := by
      rw [← hj]
      exact (hM j).1
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd i j hne) (hM i).2.1 hmj
    rw [← hij] at hj
    rw [hj]
    exact hi

end PaperFour.TransportLabels

#print axioms PaperFour.TransportLabels.transport_labels
