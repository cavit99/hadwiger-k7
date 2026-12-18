import PaperFour.ListModel
import PaperFour.HeptModel1

namespace PaperFour.HeptLift1
open C21 C21.Graph Finset
open scoped Classical
theorem hept_lift_1 : ∀ (G : Graph) (B : Fin 10 → Finset (Fin G.n)), (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → let touch := fun i j => ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y; (touch 7 8 ∧ touch 0 2 ∧ touch 0 3 ∧ touch 0 4 ∧ touch 0 5 ∧ touch 0 7 ∧ touch 0 8 ∧ touch 0 9 ∧ touch 1 3 ∧ touch 1 4 ∧ touch 1 5 ∧ touch 1 6 ∧ touch 1 7 ∧ touch 1 8 ∧ touch 1 9 ∧ touch 2 4 ∧ touch 2 5 ∧ touch 2 6 ∧ touch 2 9 ∧ touch 3 5 ∧ touch 3 6 ∧ touch 3 9 ∧ touch 4 6 ∧ touch 4 7 ∧ touch 4 8 ∧ touch 4 9 ∧ touch 5 9 ∧ touch 6 9 ∧ touch 2 7 ∧ touch 3 7 ∧ touch 5 7 ∧ touch 6 7) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B hne hconn hdisj touch ht
  let M : List (Fin 10 × Fin 10) :=
    [(7, 8), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (0, 9),
      (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 4),
      (2, 5), (2, 6), (2, 9), (3, 5), (3, 6), (3, 9), (4, 6), (4, 7),
      (4, 8), (4, 9), (5, 9), (6, 9), (2, 7), (3, 7), (5, 7), (6, 7)]
  let S : Fin 7 → List (Fin 10) :=
    fun i => [[0], [1, 8], [2, 6], [3], [4, 7], [5], [9]].getD i.val []
  let r : Fin 7 → Fin 10 := fun i => [0, 1, 2, 3, 4, 5, 9].getD i.val 0
  refine ListModel.list_model G 10 B M S r hne hconn hdisj ?_ ?_
  · intro e he
    rcases ht with ⟨h78, h02, h03, h04, h05, h07, h08, h09,
      h13, h14, h15, h16, h17, h18, h19, h24,
      h25, h26, h29, h35, h36, h39, h46, h47,
      h48, h49, h59, h69, h27, h37, h57, h67⟩
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h
      | h | h | h | h | h | h | h | h
      | h | h | h | h | h | h | h | h
      | h | h | h | h | h | h | h | h
    all_goals subst e <;> assumption
  · exact HeptModel1.hept_model_1

end PaperFour.HeptLift1

#print axioms PaperFour.HeptLift1.hept_lift_1
