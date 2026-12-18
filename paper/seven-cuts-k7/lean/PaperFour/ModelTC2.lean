import PaperFour

namespace PaperFour.ModelTC2
open C21 C21.Graph Finset
open scoped Classical
theorem model_tc2 : (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[3],[6],[7],[8],[0,1],[4,5]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,3,6,7,8,0,4] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) ∧
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(5,6),(5,8),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[3],[6],[7],[8],[0,1],[4,5]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,3,6,7,8,0,4] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) ∧
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[3],[6],[7],[8],[0,1],[4,5]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,3,6,7,8,0,4] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) ∧
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,8),(5,6),(5,7),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[3],[6],[7],[8],[0,1],[4,5]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,3,6,7,8,0,4] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  · decide

end PaperFour.ModelTC2

#print axioms PaperFour.ModelTC2.model_tc2
