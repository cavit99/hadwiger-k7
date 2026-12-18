import PaperFour

namespace PaperFour.ShoreSizes
open C21 C21.Graph Finset
open scoped Classical
theorem shore_sizes : ∀ (G : Graph) (R C : Finset (Fin G.n)), Disjoint R C → (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) → (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y) → (∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4) → (R ∪ C).card = 7 → (R.card = 3 ∧ C.card = 4) ∨ (R.card = 4 ∧ C.card = 3) := by
  intro G R C hDisj hR hC hAlpha hSeven
  have hRle : R.card ≤ 4 :=
    hAlpha R (fun _ hx => Finset.mem_union.mpr (Or.inl hx)) hR
  have hCle : C.card ≤ 4 :=
    hAlpha C (fun _ hx => Finset.mem_union.mpr (Or.inr hx)) hC
  rw [Finset.card_union_of_disjoint hDisj] at hSeven
  by_cases hRthree : R.card = 3
  · exact Or.inl ⟨hRthree, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

end PaperFour.ShoreSizes

#print axioms PaperFour.ShoreSizes.shore_sizes
