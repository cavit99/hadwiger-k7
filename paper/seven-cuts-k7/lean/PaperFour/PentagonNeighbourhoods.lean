import PaperFour

namespace PaperFour.PentagonNeighbourhoods
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_neighbourhoods : ∀ (G : Graph) (t : Fin 5 → Fin G.n) (u v : Fin G.n), (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∀ i j, ((i : Fin 5) + 1 = j ∨ (j : Fin 5) + 1 = i) → G.graph.Adj (t i) (t j)) → let A := univ.filter (fun i => G.graph.Adj u (t i)); let B := univ.filter (fun i => G.graph.Adj v (t i)); let e : Bool := decide (G.graph.Adj u v); (∀ x ∈ A, ∀ y ∈ A, ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) ∧ (e = true → Disjoint A B) := by
  intro G t u v htriangle hcycle
  dsimp only
  have hindependent (w : Fin G.n) :
      ∀ x ∈ univ.filter (fun i => G.graph.Adj w (t i)),
        ∀ y ∈ univ.filter (fun i => G.graph.Adj w (t i)),
          ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) := by
    intro x hx y hy hxy
    have hwx : G.graph.Adj w (t x) := (Finset.mem_filter.mp hx).2
    have hwy : G.graph.Adj w (t y) := (Finset.mem_filter.mp hy).2
    exact htriangle w (t x) (t y) hwx (hcycle x y hxy) hwy.symm
  refine ⟨hindependent u, hindependent v, ?_⟩
  intro he
  have huv : G.graph.Adj u v := of_decide_eq_true he
  apply Finset.disjoint_left.mpr
  intro i hiA hiB
  have hui : G.graph.Adj u (t i) := (Finset.mem_filter.mp hiA).2
  have hvi : G.graph.Adj v (t i) := (Finset.mem_filter.mp hiB).2
  exact htriangle u v (t i) huv hvi hui.symm

end PaperFour.PentagonNeighbourhoods

#print axioms PaperFour.PentagonNeighbourhoods.pentagon_neighbourhoods
