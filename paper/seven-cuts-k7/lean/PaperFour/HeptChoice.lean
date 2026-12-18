import PaperFour

namespace PaperFour.HeptChoice
open C21 C21.Graph Finset
open scoped Classical
theorem hept_choice : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Finset (Fin G.n)), let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → ((∃ a ∈ X, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 5) a)) ∨ ((∃ a ∈ Y, G.graph.Adj (t 2) a) ∧ (∃ a ∈ X, G.graph.Adj (t 5) a)) ∨ ((∃ a ∈ X, G.graph.Adj (t 3) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 6) a)) ∨ ((∃ a ∈ Y, G.graph.Adj (t 3) a) ∧ (∃ a ∈ X, G.graph.Adj (t 6) a)) ∨ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a)) ∨ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ Y, G.graph.Adj (t i) a)) ∨ (((∃ a ∈ X, G.graph.Adj (t 2) a) ∧ (∃ a ∈ X, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ Y, G.graph.Adj (t 3) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 6) a))) ∨ (((∃ a ∈ Y, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 5) a)) ∧ ((∃ a ∈ X, G.graph.Adj (t 3) a) ∧ (∃ a ∈ X, G.graph.Adj (t 6) a))) := by
  intro G t X Y
  try dsimp only
  rintro ⟨_, _, _, _, _, hcover⟩
  have hall (P : Fin 7 → Prop) (p2 : P 2) (p3 : P 3) (p5 : P 5) (p6 : P 6) :
      ∀ i ∈ ([2,3,5,6] : List (Fin 7)), P i := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with hi | hi | hi | hi | hi
    · subst i
      exact p2
    · subst i
      exact p3
    · subst i
      exact p5
    · subst i
      exact p6
    · simp at hi
  have allX := hall (fun i => ∃ a ∈ X, G.graph.Adj (t i) a)
  have allY := hall (fun i => ∃ a ∈ Y, G.graph.Adj (t i) a)
  have c2 := hcover 2 (by simp [List.mem_cons])
  have c3 := hcover 3 (by simp [List.mem_cons])
  have c5 := hcover 5 (by simp [List.mem_cons])
  have c6 := hcover 6 (by simp [List.mem_cons])
  rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;>
    rcases c5 with h5 | h5 <;> rcases c6 with h6 | h6
  all_goals
    first
    | exact .inl ⟨h2, h5⟩
    | exact .inr (.inl ⟨h2, h5⟩)
    | exact .inr (.inr (.inl ⟨h3, h6⟩))
    | exact .inr (.inr (.inr (.inl ⟨h3, h6⟩)))
    | exact .inr (.inr (.inr (.inr (.inl (allX h2 h3 h5 h6)))))
    | exact .inr (.inr (.inr (.inr (.inr (.inl (allY h2 h3 h5 h6))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨⟨h2, h5⟩, ⟨h3, h6⟩⟩))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨h2, h5⟩, ⟨h3, h6⟩⟩))))))

end PaperFour.HeptChoice

#print axioms PaperFour.HeptChoice.hept_choice
