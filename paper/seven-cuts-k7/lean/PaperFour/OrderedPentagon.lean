import PaperFour.JoinPentagon
import PaperFour.PentagonOrder
import PaperFour.PentagonHost

namespace PaperFour.OrderedPentagon
open C21 C21.Graph Finset
open scoped Classical
theorem ordered_pentagon : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n) (z : Fin 5 → Fin G.n), Function.Injective z → u ≠ v → (∀ i, z i ≠ u ∧ z i ≠ v) → (∀ x, x ∈ T ↔ x = u ∨ x = v ∨ ∃ i, z i = x) → (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∀ i j : Fin 5, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i)) → let A := univ.filter (fun i => G.graph.Adj u (z i)); let B := univ.filter (fun i => G.graph.Adj v (z i)); let e : Bool := decide (G.graph.Adj u v); A.card ≤ B.card → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ (∀ i j : Fin 5, G.graph.Adj (t (Fin.castAdd 2 i)) (t (Fin.castAdd 2 j)) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ ∃ (A B : Finset (Fin 5)) (e : Bool), (A,B,e) ∈ [((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] ∧ (∀ i : Fin 5, (G.graph.Adj (t 5) (t (Fin.castAdd 2 i)) ↔ i ∈ A) ∧ (G.graph.Adj (t 6) (t (Fin.castAdd 2 i)) ↔ i ∈ B)) ∧ (G.graph.Adj (t 5) (t 6) ↔ e = true) := by
  intro G T u v z hz huv hne hT htriangle hcycle
  dsimp only
  intro hcard
  obtain ⟨p, hp, hrow⟩ :=
    PaperFour.PentagonHost.pentagon_host G z u v htriangle
      (fun i j hij => (hcycle i j).mpr hij) hcard
  obtain ⟨t, ht, htT, hlabels⟩ :=
    PaperFour.JoinPentagon.join_pentagon G T u v z hz huv hne hT p
  obtain ⟨htcycle, htattach, htedge⟩ :=
    PaperFour.PentagonOrder.pentagon_order G T u v z hcycle p hp t hlabels
  refine ⟨t, ht, htT, htcycle, ?_⟩
  exact ⟨_, _, _, hrow, htattach, htedge⟩

end PaperFour.OrderedPentagon

#print axioms PaperFour.OrderedPentagon.ordered_pentagon
