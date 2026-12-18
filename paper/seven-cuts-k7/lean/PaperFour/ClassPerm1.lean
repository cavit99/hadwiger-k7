import PaperFour

namespace PaperFour.ClassPerm1
open C21 C21.Graph Finset
open scoped Classical
theorem class_perm_1 : (let E := ([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([2,3,4,5,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([5,3,4,2,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([5,2,3,4,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([5,3,4,2,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  · decide

end PaperFour.ClassPerm1

#print axioms PaperFour.ClassPerm1.class_perm_1
