import PaperFour.PentClassification
import PaperFour.RemainingTwo

namespace PaperFour.PentCase
open C21 C21.Graph Finset
open scoped Classical
theorem pent_case : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∃ z : Fin 5 → Fin G.n, Function.Injective z ∧ (∀ i, z i ∈ T) ∧ (∀ i j : Fin 5, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i))) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ ∃ E ∈ ([([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j) := by
  intro G T hcard htriangle hpent
  obtain ⟨z, hz_inj, hz_mem, hz_adj⟩ := hpent
  obtain ⟨u, v, huv, hz_avoid, hT⟩ :=
    PaperFour.RemainingTwo.remaining_two G T hcard z hz_inj hz_mem
  exact PaperFour.PentClassification.pent_classification G T u v z
    hz_inj huv hz_avoid hT htriangle hz_adj

end PaperFour.PentCase

#print axioms PaperFour.PentCase.pent_case
