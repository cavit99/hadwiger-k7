import PaperFour.PentagonNeighbourhoods
import PaperFour.PentagonRows

namespace PaperFour.PentagonHost
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_host : ∀ (G : Graph) (t : Fin 5 → Fin G.n) (u v : Fin G.n), (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∀ i j, ((i : Fin 5) + 1 = j ∨ (j : Fin 5) + 1 = i) → G.graph.Adj (t i) (t j)) → let A := univ.filter (fun i => G.graph.Adj u (t i)); let B := univ.filter (fun i => G.graph.Adj v (t i)); let e : Bool := decide (G.graph.Adj u v); A.card ≤ B.card → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ (A.image p,B.image p,e) ∈ [((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] := by
  intro G t u v htriangle hcycle
  dsimp only
  intro hcard
  have h := PaperFour.PentagonNeighbourhoods.pentagon_neighbourhoods
    G t u v htriangle hcycle
  refine PaperFour.PentagonRows.pentagon_rows _ _ _ ?_ ?_ hcard ?_
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h.1
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h.2.1
  · simpa only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq] using h.2.2

end PaperFour.PentagonHost

#print axioms PaperFour.PentagonHost.pentagon_host
