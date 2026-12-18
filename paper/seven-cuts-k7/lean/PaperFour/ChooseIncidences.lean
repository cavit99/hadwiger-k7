import PaperFour

namespace PaperFour.ChooseIncidences
open C21 C21.Graph Finset
open scoped Classical
theorem choose_incidences : ∀ (G : Graph) (H L W : Finset (Fin G.n)), (∀ x ∈ W, (∃ y ∈ H, G.graph.Adj x y) ∨ (∃ y ∈ L, G.graph.Adj x y)) → ∃ f : Fin G.n → Bool, (∀ x ∈ W, f x = true → (∃ y ∈ H, G.graph.Adj x y)) ∧ (∀ x ∈ W, f x = false → (∃ y ∈ L, G.graph.Adj x y)) := by
  classical
  intro G H L W h
  refine ⟨fun x => decide (∃ y ∈ H, G.graph.Adj x y), ?_, ?_⟩
  · intro x _ hx
    exact of_decide_eq_true hx
  · intro x hx hf
    rcases h x hx with hH | hL
    · simp [hH] at hf
    · exact hL

end PaperFour.ChooseIncidences

#print axioms PaperFour.ChooseIncidences.choose_incidences
