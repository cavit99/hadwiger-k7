import PaperFour

namespace PaperFour.ModelTD4
open C21 C21.Graph Finset
open scoped Classical
theorem model_td4 : (let M : List (Fin 9 × Fin 9) := [(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7)]; let S : Fin 7 → List (Fin 9) := fun i => ([[1],[2],[4],[6],[7],[0,3],[5,8]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([1,2,4,6,7,0,5] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) ∧
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,7),(4,5),(4,6),(4,7),(4,8),(5,6),(5,8),(6,7)]; let S : Fin 7 → List (Fin 9) := fun i => ([[1],[2],[4],[6],[7],[0,3],[5,8]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([1,2,4,6,7,0,5] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) := by
  constructor
  · dsimp only []
    constructor
    · decide
    · decide
  · dsimp only []
    constructor
    · decide
    · decide

end PaperFour.ModelTD4

#print axioms PaperFour.ModelTD4.model_td4
