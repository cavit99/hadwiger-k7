import PaperFour

namespace PaperFour.ClassPerm3
open C21 C21.Graph Finset
open scoped Classical
theorem class_perm_3 : (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([4,5,2,3,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([4,3,2,1,0,5,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([4,5,2,3,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([2,3,5,6,4,0,1] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end PaperFour.ClassPerm3

#print axioms PaperFour.ClassPerm3.class_perm_3
