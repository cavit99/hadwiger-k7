import PaperFour

namespace PaperFour.HeptModel2
open C21 C21.Graph Finset
open scoped Classical
theorem hept_model_2 : let M := ([(7,8),(9,10),(0,2),(0,3),(0,4),(0,5),(0,7),(0,8),(0,9),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6),(4,7),(4,8),(4,9),(4,10),(2,7),(2,9),(3,8),(3,10),(5,7),(5,9),(6,8),(6,10)] : List (Fin 11 × Fin 11)); let S : Fin 7 → List (Fin 11) := fun i => ([[0],[1,7],[2],[3,5],[4,8],[6,10],[9]] : List (List (Fin 11))).getD i.val []; let r : Fin 7 → Fin 11 := fun i => ([0,1,2,3,4,6,9] : List (Fin 11)).getD i.val 0; let adj := fun x y : Fin 11 => M.contains (x,y) || M.contains (y,x); (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧ (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true) := by
  dsimp only
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

end PaperFour.HeptModel2

#print axioms PaperFour.HeptModel2.hept_model_2
