import PaperFour.ListModel
import PaperFour.HeptModel2

namespace PaperFour.HeptLift2
open C21 C21.Graph Finset
open scoped Classical
theorem hept_lift_2 : ∀ (G : Graph) (B : Fin 11 → Finset (Fin G.n)), (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → let touch := fun i j => ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y; (touch 7 8 ∧ touch 9 10 ∧ touch 0 2 ∧ touch 0 3 ∧ touch 0 4 ∧ touch 0 5 ∧ touch 0 7 ∧ touch 0 8 ∧ touch 0 9 ∧ touch 0 10 ∧ touch 1 3 ∧ touch 1 4 ∧ touch 1 5 ∧ touch 1 6 ∧ touch 1 7 ∧ touch 1 8 ∧ touch 1 9 ∧ touch 1 10 ∧ touch 2 4 ∧ touch 2 5 ∧ touch 2 6 ∧ touch 3 5 ∧ touch 3 6 ∧ touch 4 6 ∧ touch 4 7 ∧ touch 4 8 ∧ touch 4 9 ∧ touch 4 10 ∧ touch 2 7 ∧ touch 2 9 ∧ touch 3 8 ∧ touch 3 10 ∧ touch 5 7 ∧ touch 5 9 ∧ touch 6 8 ∧ touch 6 10) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hne hconn hdis
  dsimp only
  intro ht
  let M : List (Fin 11 × Fin 11) :=
    [(7, 8), (9, 10), (0, 2), (0, 3),
      (0, 4), (0, 5), (0, 7), (0, 8), (0, 9),
      (0, 10), (1, 3), (1, 4), (1, 5),
      (1, 6), (1, 7), (1, 8), (1, 9), (1, 10),
      (2, 4), (2, 5), (2, 6), (3, 5),
      (3, 6), (4, 6), (4, 7), (4, 8), (4, 9),
      (4, 10), (2, 7), (2, 9), (3, 8),
      (3, 10), (5, 7), (5, 9), (6, 8), (6, 10)]
  let S : Fin 7 → List (Fin 11) := fun i =>
    ([[0], [1, 7], [2], [3, 5], [4, 8], [6, 10], [9]] :
      List (List (Fin 11))).getD i.val []
  let r : Fin 7 → Fin 11 := fun i =>
    ([0, 1, 2, 3, 4, 6, 9] : List (Fin 11)).getD i.val 0
  refine PaperFour.ListModel.list_model G 11 B M S r hne hconn hdis ?_ ?_
  · intro e he
    rcases ht with
      ⟨h7_8, h9_10, h0_2, h0_3,
        h0_4, h0_5, h0_7, h0_8, h0_9,
        h0_10, h1_3, h1_4, h1_5,
        h1_6, h1_7, h1_8, h1_9, h1_10,
        h2_4, h2_5, h2_6, h3_5,
        h3_6, h4_6, h4_7, h4_8, h4_9,
        h4_10, h2_7, h2_9, h3_8,
        h3_10, h5_7, h5_9, h6_8, h6_10⟩
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  · exact PaperFour.HeptModel2.hept_model_2

end PaperFour.HeptLift2

#print axioms PaperFour.HeptLift2.hept_lift_2
