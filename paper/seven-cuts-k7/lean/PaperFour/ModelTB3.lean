import PaperFour

namespace PaperFour.ModelTB3
open C21 C21.Graph Finset
open scoped Classical
theorem model_tb3_block1 :
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)]
     let S : Fin 7 → List (Fin 9) := fun i => ([[2],[4],[5],[6],[7],[0,1],[3,8]] : List (List (Fin 9))).getD i.val []
     let r : Fin 7 → Fin 9 := fun i => ([2,4,5,6,7,0,3] : List (Fin 9)).getD i.val 0
     let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x)
     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
     (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) := by
  dsimp
  refine And.intro ?_ ?_
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
theorem model_tb3_block2 :
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,4),(0,5),(0,6),(0,8),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)]
     let S : Fin 7 → List (Fin 9) := fun i => ([[2],[4],[5],[6],[7],[0,1],[3,8]] : List (List (Fin 9))).getD i.val []
     let r : Fin 7 → Fin 9 := fun i => ([2,4,5,6,7,0,3] : List (Fin 9)).getD i.val 0
     let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x)
     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
     (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
theorem model_tb3_block3 :
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)]
     let S : Fin 7 → List (Fin 9) := fun i => ([[2],[4],[5],[6],[7],[0,1],[3,8]] : List (List (Fin 9))).getD i.val []
     let r : Fin 7 → Fin 9 := fun i => ([2,4,5,6,7,0,3] : List (Fin 9)).getD i.val 0
     let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x)
     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
     (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) := by
  refine And.intro ?_ ?_
  · intro i
    fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals decide
theorem model_tb3 : (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[4],[5],[6],[7],[0,1],[3,8]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,4,5,6,7,0,3] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) ∧
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,4),(0,5),(0,6),(0,8),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[4],[5],[6],[7],[0,1],[3,8]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,4,5,6,7,0,3] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) ∧
    (let M : List (Fin 9 × Fin 9) := [(7,8),(0,1),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8)]; let S : Fin 7 → List (Fin 9) := fun i => ([[2],[4],[5],[6],[7],[0,1],[3,8]] : List (List (Fin 9))).getD i.val []; let r : Fin 7 → Fin 9 := fun i => ([2,4,5,6,7,0,3] : List (Fin 9)).getD i.val 0; let adj := fun x y : Fin 9 => M.contains (x,y) || M.contains (y,x);     (∀ i : Fin 7, r i ∈ S i ∧ (S i).all (fun j => j == r i || adj (r i) j) = true) ∧
    (∀ i j : Fin 7, i ≠ j → (S i).all (fun u => !(S j).contains u) = true ∧ (S i).any (fun u => (S j).any (adj u)) = true)) := by
  exact ⟨model_tb3_block1, model_tb3_block2, model_tb3_block3⟩

end PaperFour.ModelTB3

#print axioms PaperFour.ModelTB3.model_tb3
