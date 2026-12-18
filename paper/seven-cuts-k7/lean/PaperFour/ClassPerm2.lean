import PaperFour

namespace PaperFour.ClassPerm2
open C21 C21.Graph Finset
open scoped Classical
lemma class_perm_2_42 :
    (let E := ([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([0,3,4,5,1,2,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> decide
lemma class_perm_2_43 :
    (let E := ([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([5,2,3,4,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  decide
lemma class_perm_2_44 :
    (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([2,6,1,0,3,4,5] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  refine ⟨?_, ?_⟩
  · decide
  · decide
lemma class_perm_2_47 :
    (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([4,5,3,2,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  dsimp
  refine ⟨?_, ?_⟩
  · decide
  · decide
theorem class_perm_2 : (let E := ([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([0,3,4,5,1,2,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([5,2,3,4,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([2,6,1,0,3,4,5] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) ∧
    (let E := ([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)); let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); let M := ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); let p := fun i : Fin 7 => ([4,5,3,2,0,1,6] : List (Fin 7)).getD i.val 0; (∀ i j, p i = p j → i = j) ∧ (∀ i j : Fin 7, f i j = (M.contains (p i,p j) || M.contains (p j,p i)))) := by
  exact ⟨class_perm_2_42, class_perm_2_43, class_perm_2_44, class_perm_2_47⟩

end PaperFour.ClassPerm2

#print axioms PaperFour.ClassPerm2.class_perm_2
