import PaperFour.Bundle

namespace PaperFour.TransportAvoid
open C21 C21.Graph Finset
open scoped Classical
theorem transport_avoid : ∀ (G : Graph) (A E W : Finset (Fin G.n)) (t s : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)), E ⊆ A → W ⊆ G.boundary A → W ⊆ G.boundary E → (Function.Injective t ∧ Function.Injective s ∧ (∀ x, x ∈ G.boundary A ↔ ∃ i, t i = x) ∧ (∀ x, x ∈ G.boundary E ↔ ∃ i, s i = x) ∧ (∀ i, t i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (t i) (A \ E)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i, t i ∈ G.boundary E → M i = {t i})) → ∀ i, Disjoint (M i) E ∧ M i ⊆ insert (t i) A ∧ (t i ∈ W → M i = {t i}) := by
  classical
  intro G A E W t s M hEA _ hWE h i
  rcases h with ⟨_, _, ht, _, hM, _, _, hsingle⟩
  have htA : t i ∉ A :=
    (PaperFour.Bundle.boundary_mem_iff.mp ((ht (t i)).mpr ⟨i, rfl⟩)).1
  have hsupp : M i ⊆ insert (t i) (A \ E) := (hM i).2.2
  refine ⟨Finset.disjoint_left.mpr ?_, ?_, fun hi => hsingle i (hWE hi)⟩
  · intro x hx hxE
    rcases Finset.mem_insert.mp (hsupp hx) with heq | hd
    · rw [heq] at hxE
      exact htA (hEA hxE)
    · exact (Finset.mem_sdiff.mp hd).2 hxE
  · intro x hx
    apply Finset.mem_insert.mpr
    rcases Finset.mem_insert.mp (hsupp hx) with heq | hd
    · exact Or.inl heq
    · exact Or.inr (Finset.mem_sdiff.mp hd).1

end PaperFour.TransportAvoid

#print axioms PaperFour.TransportAvoid.transport_avoid
