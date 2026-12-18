import PaperFour

namespace PaperFour.PentEdges2
open C21 C21.Graph Finset
open scoped Classical
theorem pent_edges_2 : ∀ (A B : Finset (Fin 5)) (e : Bool), (A,B,e) ∈ [((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false)] → ∃ E ∈ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 5, f (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ (∀ i : Fin 5, (f 5 (Fin.castAdd 2 i) ↔ i ∈ A) ∧ (f 6 (Fin.castAdd 2 i) ↔ i ∈ B)) ∧ (f 5 6 ↔ e = true) ∧ ¬ f 5 5 ∧ ¬ f 6 6 := by
  intro A B e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨[(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)], ?_, ?_⟩
    · decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨[(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)], ?_, ?_⟩
    · decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨[(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)], ?_, ?_⟩
    · decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨[(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)], ?_, ?_⟩
    · decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨[(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)], ?_, ?_⟩
    · decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PaperFour.PentEdges2

#print axioms PaperFour.PentEdges2.pent_edges_2
