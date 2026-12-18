import PaperFour

namespace PaperFour.OuterIncidences
open C21 C21.Graph Finset
open scoped Classical
theorem outer_incidences : ∀ (G : Graph) (E C : Finset (Fin G.n)), C.card = 3 → (∀ t ∈ C, 2 ≤ (E ∩ G.neighbours t).card) → 6 ≤ ∑ t ∈ C, (E ∩ G.neighbours t).card := by
  intro G E C hC h
  calc
    6 = ∑ _t ∈ C, (2 : ℕ) := by
      rw [Finset.sum_const, hC] <;> decide
    _ ≤ ∑ t ∈ C, (E ∩ G.neighbours t).card :=
      Finset.sum_le_sum (fun t ht => h t ht)

end PaperFour.OuterIncidences

#print axioms PaperFour.OuterIncidences.outer_incidences
