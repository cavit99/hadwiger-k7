import PaperFour.SpareRows

namespace PaperFour.SpareGroup
open C21 C21.Graph Finset
open scoped Classical
theorem spare_group : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ E ∈ [([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → ∃ X Y : Finset (Fin G.n), X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ t 3 ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = t 3 := by
  intro G T t ht hT E hE
  dsimp only
  intro h
  apply PaperFour.SpareRows.spare_rows G T t ht hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with h₁ | h₂ | h₃ | h₄
  · subst E
    exact Or.inl h
  · subst E
    exact Or.inr (Or.inl h)
  · subst E
    exact Or.inr (Or.inr (Or.inl h))
  · subst E
    exact Or.inr (Or.inr (Or.inr h))

end PaperFour.SpareGroup

#print axioms PaperFour.SpareGroup.spare_group
