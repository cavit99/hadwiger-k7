import PaperFour.BipEdges9
import PaperFour.BipEdges10
import PaperFour.BipEdges11

namespace PaperFour.BipBatch3
open C21 C21.Graph Finset
open scoped Classical
theorem bip_batch_3 : ∀ (X Y Z : Finset (Fin 4)), (X,Y,Z) ∈ ([(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)))] ++ [(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))]) → ∃ E ∈ ([([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 4, ¬ f (Fin.castAdd 3 i) (Fin.castAdd 3 j)) ∧ (∀ i j : Fin 3, ¬ f (Fin.natAdd 4 i) (Fin.natAdd 4 j)) ∧ (∀ i : Fin 3, ∀ j : Fin 4, f (Fin.natAdd 4 i) (Fin.castAdd 3 j) ↔ j ∈ (if i = 0 then X else if i = 1 then Y else Z)) := by
  intro X Y Z h
  simp only [List.mem_append, or_assoc] at h ⊢
  rcases h with h | h | h
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges9.bip_edges_9 X Y Z h
    exact ⟨E, Or.inl hE, hf⟩
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges10.bip_edges_10 X Y Z h
    exact ⟨E, Or.inr (Or.inl hE), hf⟩
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges11.bip_edges_11 X Y Z h
    exact ⟨E, Or.inr (Or.inr hE), hf⟩

end PaperFour.BipBatch3

#print axioms PaperFour.BipBatch3.bip_batch_3
