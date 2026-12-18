import PaperFour

namespace PaperFour.HallThree
open C21 C21.Graph Finset
open scoped Classical
theorem hall_three : ∀ N : Fin 3 → Finset (Fin 4), (∀ S : Finset (Fin 3), S.card ≤ (S.biUnion N).card) → (∀ i, (N i).Nonempty) ∧ (∀ i j, i ≠ j → 2 ≤ (N i ∪ N j).card) ∧ (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 3 ≤ (N i ∪ N j ∪ N k).card) := by
  intro N h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply Finset.card_pos.mp
    simpa [Finset.biUnion_singleton] using h ({i} : Finset (Fin 3))
  · intro i j hij
    have hi : i ∉ ({j} : Finset (Fin 3)) := by simp [hij]
    simpa [Finset.card_insert_of_notMem hi, Finset.biUnion_insert,
      Finset.biUnion_singleton] using h ({i, j} : Finset (Fin 3))
  · intro i j k hij hik hjk
    have hi : i ∉ ({j, k} : Finset (Fin 3)) := by simp [hij, hik]
    have hj : j ∉ ({k} : Finset (Fin 3)) := by simp [hjk]
    simpa [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
      Finset.biUnion_insert, Finset.biUnion_singleton, Finset.union_assoc] using
      h ({i, j, k} : Finset (Fin 3))

end PaperFour.HallThree

#print axioms PaperFour.HallThree.hall_three
