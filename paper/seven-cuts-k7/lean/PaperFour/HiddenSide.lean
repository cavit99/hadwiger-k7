import PaperFour

namespace PaperFour.HiddenSide
open C21 C21.Graph Finset
open scoped Classical
theorem hidden_side : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)) (Z : Fin 7 → Finset (Fin G.n)), Disjoint A B → (∀ i, t i ∉ B) → (∀ i, t i ∈ Z i ∧ Z i ⊆ insert (t i) A) → (∀ i, (∃ y ∈ B, G.graph.Adj (t i) y)) → (∀ i, Disjoint (Z i) B) ∧ ∀ i, (∃ x ∈ (Z i), ∃ y ∈ B, G.graph.Adj x y) := by
  intro G t A B Z hAB ht hZ hAdj
  constructor
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    rcases Finset.mem_insert.mp ((hZ i).2 hx) with hxt | hxA
    · rw [hxt] at hxB
      exact ht i hxB
    · exact Finset.disjoint_left.mp hAB hxA hxB
  · intro i
    exact ⟨t i, (hZ i).1, hAdj i⟩

end PaperFour.HiddenSide

#print axioms PaperFour.HiddenSide.hidden_side
