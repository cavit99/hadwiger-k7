import PaperFour.BipEdges1
import PaperFour.BipEdges2
import PaperFour.BipEdges3
import PaperFour.BipEdges4

namespace PaperFour.BipBatch1
open C21 C21.Graph Finset
open scoped Classical
theorem bip_batch_1 : ∀ (X Y Z : Finset (Fin 4)), (X,Y,Z) ∈ ([(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)))]) → ∃ E ∈ ([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 4, ¬ f (Fin.castAdd 3 i) (Fin.castAdd 3 j)) ∧ (∀ i j : Fin 3, ¬ f (Fin.natAdd 4 i) (Fin.natAdd 4 j)) ∧ (∀ i : Fin 3, ∀ j : Fin 4, f (Fin.natAdd 4 i) (Fin.castAdd 3 j) ↔ j ∈ (if i = 0 then X else if i = 1 then Y else Z)) := by
  intro X Y Z h
  simp only [List.mem_append, or_assoc] at h
  rcases h with h₁ | h₂ | h₃ | h₄
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges1.bip_edges_1 X Y Z h₁
    refine ⟨E, ?_, hf⟩
    simp only [List.mem_append, or_assoc]
    exact Or.inl hE
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges2.bip_edges_2 X Y Z h₂
    refine ⟨E, ?_, hf⟩
    simp only [List.mem_append, or_assoc]
    exact Or.inr (Or.inl hE)
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges3.bip_edges_3 X Y Z h₃
    refine ⟨E, ?_, hf⟩
    simp only [List.mem_append, or_assoc]
    exact Or.inr (Or.inr (Or.inl hE))
  · obtain ⟨E, hE, hf⟩ := PaperFour.BipEdges4.bip_edges_4 X Y Z h₄
    refine ⟨E, ?_, hf⟩
    simp only [List.mem_append, or_assoc]
    exact Or.inr (Or.inr (Or.inr hE))

end PaperFour.BipBatch1

#print axioms PaperFour.BipBatch1.bip_batch_1
