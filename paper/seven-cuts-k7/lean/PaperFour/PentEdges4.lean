import PaperFour

namespace PaperFour.PentEdges4
open C21 C21.Graph Finset
open scoped Classical
theorem pent_edges_4 : ∀ (A B : Finset (Fin 5)) (e : Bool), (A,B,e) ∈ [(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] → ∃ E ∈ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 5, f (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ (∀ i : Fin 5, (f 5 (Fin.castAdd 2 i) ↔ i ∈ A) ∧ (f 6 (Fin.castAdd 2 i) ↔ i ∈ B)) ∧ (f 5 6 ↔ e = true) ∧ ¬ f 5 5 ∧ ¬ f 6 6 := by
  intro A B e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (5, 6), (0, 5), (1, 6), (4, 6)],
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5), (0, 6), (2, 6)],
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5), (1, 6), (3, 6)],
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5), (2, 6), (4, 6)],
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨[(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (5, 6), (0, 5), (2, 5), (1, 6), (3, 6)],
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

end PaperFour.PentEdges4

#print axioms PaperFour.PentEdges4.pent_edges_4
