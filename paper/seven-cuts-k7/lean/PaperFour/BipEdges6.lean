import PaperFour

namespace PaperFour.BipEdges6
open C21 C21.Graph Finset
open scoped Classical
theorem bip_edges_6 : ∀ (X Y Z : Finset (Fin 4)), (X,Y,Z) ∈ [(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4)))] → ∃ E ∈ [([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 4, ¬ f (Fin.castAdd 3 i) (Fin.castAdd 3 j)) ∧ (∀ i j : Fin 3, ¬ f (Fin.natAdd 4 i) (Fin.natAdd 4 j)) ∧ (∀ i : Fin 3, ∀ j : Fin 4, f (Fin.natAdd 4 i) (Fin.castAdd 3 j) ↔ j ∈ (if i = 0 then X else if i = 1 then Y else Z)) := by
  intro X Y Z h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨[(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], ?_, ?_⟩
    · decide +kernel
    · dsimp only
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨[(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)], ?_, ?_⟩
    · decide +kernel
    · dsimp only
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨[(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)], ?_, ?_⟩
    · decide +kernel
    · dsimp only
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨[(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)], ?_, ?_⟩
    · decide +kernel
    · dsimp only
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · refine ⟨[(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)], ?_, ?_⟩
    · decide +kernel
    · dsimp only
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end PaperFour.BipEdges6

#print axioms PaperFour.BipEdges6.bip_edges_6
