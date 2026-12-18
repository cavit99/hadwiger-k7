import PaperFour.PentEdges1
import PaperFour.PentEdges2
import PaperFour.PentEdges3
import PaperFour.PentEdges4

namespace PaperFour.PentBatch1
open C21 C21.Graph Finset
open scoped Classical
theorem pent_batch_1 : ∀ (A B : Finset (Fin 5)) (e : Bool), (A,B,e) ∈ ([((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),true)] ++ [((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false)] ++ [(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] ++ [(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)]) → ∃ E ∈ ([([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 5, f (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ (∀ i : Fin 5, (f 5 (Fin.castAdd 2 i) ↔ i ∈ A) ∧ (f 6 (Fin.castAdd 2 i) ↔ i ∈ B)) ∧ (f 5 6 ↔ e = true) ∧ ¬ f 5 5 ∧ ¬ f 6 6 := by
  intro A B e h
  simp only [List.append_assoc] at h ⊢
  simp only [List.mem_append] at h ⊢
  rcases h with h₁ | h₂ | h₃ | h₄
  · obtain ⟨E, hE, hf⟩ := PaperFour.PentEdges1.pent_edges_1 A B e h₁
    exact ⟨E, Or.inl hE, hf⟩
  · obtain ⟨E, hE, hf⟩ := PaperFour.PentEdges2.pent_edges_2 A B e h₂
    exact ⟨E, Or.inr (Or.inl hE), hf⟩
  · obtain ⟨E, hE, hf⟩ := PaperFour.PentEdges3.pent_edges_3 A B e h₃
    exact ⟨E, Or.inr (Or.inr (Or.inl hE)), hf⟩
  · obtain ⟨E, hE, hf⟩ := PaperFour.PentEdges4.pent_edges_4 A B e h₄
    exact ⟨E, Or.inr (Or.inr (Or.inr hE)), hf⟩

end PaperFour.PentBatch1

#print axioms PaperFour.PentBatch1.pent_batch_1
