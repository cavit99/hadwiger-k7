import PaperFour.SortLabels

namespace PaperFour.OrderRows
open C21 C21.Graph Finset
open scoped Classical
theorem order_rows : ∀ N : Fin 3 → Finset (Fin 4), let score := fun i : Fin 3 => ∑ j : Fin 3, (N i ∩ N j).card; ∃ p : Fin 3 ≃ Fin 3, ∀ i j : Fin 3, i < j → (N (p i)).card ≤ (N (p j)).card ∧ ((N (p i)).card = (N (p j)).card → score (p j) ≤ score (p i)) := by
  intro N
  let score := fun i : Fin 3 => ∑ j : Fin 3, (N i ∩ N j).card
  change ∃ p : Fin 3 ≃ Fin 3, ∀ i j : Fin 3, i < j →
    (N (p i)).card ≤ (N (p j)).card ∧
      ((N (p i)).card = (N (p j)).card → score (p j) ≤ score (p i))
  have hscore (i : Fin 3) : score i ≤ 12 := by
    change (∑ j : Fin 3, (N i ∩ N j).card) ≤ 12
    calc
      (∑ j : Fin 3, (N i ∩ N j).card) ≤ ∑ _j : Fin 3, (4 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.subset_univ (N i ∩ N j))
      _ = 12 := by simp
  let key := fun i : Fin 3 => 13 * (N i).card + (12 - score i)
  obtain ⟨q, hq⟩ := PaperFour.SortLabels.sort_labels 3 key
  refine ⟨q.symm, ?_⟩
  intro i j hij
  have hkey := hq (q.symm i) (q.symm j) (by simpa using hij)
  change 13 * (N (q.symm i)).card + (12 - score (q.symm i)) ≤
    13 * (N (q.symm j)).card + (12 - score (q.symm j)) at hkey
  have hi := hscore (q.symm i)
  have hj := hscore (q.symm j)
  constructor
  · omega
  · intro heq
    omega

end PaperFour.OrderRows

#print axioms PaperFour.OrderRows.order_rows
