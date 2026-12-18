import PaperFour.TwoCompletions

namespace PaperFour.DoubleFour
open C21 C21.Graph Finset
open scoped Classical
theorem double_four : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Fin 7 → Finset (Fin G.n)), Function.Injective t →
∀ (A B : Finset (Fin G.n)), Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ i, X i ⊆ insert (t i) A ∧ Y i ⊆ insert (t i) B) →
(∀ i, t i ∈ X i ∧ t i ∈ Y i) →
(∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) →
(∀ i, (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y)) →
∀ (R S : Finset (Fin 7)), (∀ i j, i ≠ j → i ∈ R → j ∈ R → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y)) → (∀ i j, i ≠ j → i ∈ S → j ∈ S → (∃ x ∈ Y i, ∃ y ∈ Y j, G.graph.Adj x y)) → (∀ i j, i ≠ j → ¬ G.graph.Adj (t i) (t j) → (i ∈ R ∧ j ∈ R) ∨ (i ∈ S ∧ j ∈ S)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G t X Y ht A B hAB htAB hloc hroot hdisj hconn R S hR hS hcover
  refine PaperFour.TwoCompletions.two_completions G t X Y ht A B
    hAB htAB hloc hroot hdisj hconn ?_
  intro i j hij
  by_cases hadj : G.graph.Adj (t i) (t j)
  · exact Or.inl ⟨t i, (hroot i).1, t j, (hroot j).1, hadj⟩
  · rcases hcover i j hij hadj with h | h
    · exact Or.inl (hR i j hij h.1 h.2)
    · exact Or.inr (hS i j hij h.1 h.2)

end PaperFour.DoubleFour

#print axioms PaperFour.DoubleFour.double_four
