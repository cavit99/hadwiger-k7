import PaperFour

namespace PaperFour.ClassPerm7
open C21 C21.Graph Finset
open scoped Classical
theorem class_perm_7 : (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([0,2,6,4,1,3,5] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([1,4,2,3,0,5,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

end PaperFour.ClassPerm7

#print axioms PaperFour.ClassPerm7.class_perm_7
