import PaperFour

namespace PaperFour.HeptModel0
open C21 C21.Graph Finset
open scoped Classical
theorem hept_model_0 : let M := ([(7,8),(0,2),(0,3),(0,4),(0,5),(0,7),(0,8),(0,9),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(2,4),(2,5),(2,6),(2,9),(3,5),(3,6),(3,9),(4,6),(4,7),(4,8),(4,9),(5,9),(6,9),(2,7),(5,8)] : List (Fin 10 × Fin 10)); let S : Fin 7 → List (Fin 10) := fun i => ([[0],[1,7],[2],[3,6],[4],[5,8],[9]] : List (List (Fin 10))).getD i.val []; let r : Fin 7 → Fin 10 := fun i => ([0,1,2,3,4,5,9] : List (Fin 10)).getD i.val 0; let adj := fun x y : Fin 10 => M.contains (x,y) || M.contains (y,x); (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧ (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true) := by
  constructor <;> decide +kernel

end PaperFour.HeptModel0

#print axioms PaperFour.HeptModel0.hept_model_0
