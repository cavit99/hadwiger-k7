import PaperFour

namespace PaperFour.CoverEdges
open C21 C21.Graph Finset
open scoped Classical
theorem cover_edges : ∀ (E : List (Fin 7 × Fin 7)), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); ∀ (R S : List (Fin 7)), (∀ e ∈ E, (e.1 ∈ R ∧ e.2 ∈ R) ∨ (e.1 ∈ S ∧ e.2 ∈ S)) → ∀ i j, f i j = true → (i ∈ R.toFinset ∧ j ∈ R.toFinset) ∨ (i ∈ S.toFinset ∧ j ∈ S.toFinset) := by
  intro E
  dsimp only
  intro R S h i j hij
  have hm : (i, j) ∈ E ∨ (j, i) ∈ E := by
    first
    | simpa only [Bool.or_eq_true, List.contains_iff_mem] using hij
    | simpa using hij
  rcases hm with hf | hr
  · simpa using h (i, j) hf
  · simpa [and_comm] using h (j, i) hr

end PaperFour.CoverEdges

#print axioms PaperFour.CoverEdges.cover_edges
