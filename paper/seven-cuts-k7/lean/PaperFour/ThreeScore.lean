import PaperFour

namespace PaperFour.ThreeScore
open C21 C21.Graph Finset
open scoped Classical
theorem three_score : ∀ N : Fin 3 → Finset (Fin 4), let score := fun i : Fin 3 => ∑ j : Fin 3, (N i ∩ N j).card; ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → score i = (N i).card + (N i ∩ N j).card + (N i ∩ N k).card := by
  intro N
  dsimp only
  intro i j k hij hik hjk
  have hi : i ∉ ({j, k} : Finset (Fin 3)) := by
    simp [hij, hik]
  have hj : j ∉ ({k} : Finset (Fin 3)) := by
    simp [hjk]
  have hcard : ({i, j, k} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
    simp
  have hrows : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard]
  rw [← hrows, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton]
  simp [Nat.add_assoc]

end PaperFour.ThreeScore

#print axioms PaperFour.ThreeScore.three_score
