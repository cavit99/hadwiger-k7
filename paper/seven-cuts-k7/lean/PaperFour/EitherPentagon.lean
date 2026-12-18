import PaperFour.OrderedPentagon

namespace PaperFour.EitherPentagon
open C21 C21.Graph Finset
open scoped Classical
theorem either_pentagon : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n) (z : Fin 5 → Fin G.n), Function.Injective z → u ≠ v → (∀ i, z i ≠ u ∧ z i ≠ v) → (∀ x, x ∈ T ↔ x = u ∨ x = v ∨ ∃ i, z i = x) → (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∀ i j : Fin 5, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i)) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ (∀ i j : Fin 5, G.graph.Adj (t (Fin.castAdd 2 i)) (t (Fin.castAdd 2 j)) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ ∃ (A B : Finset (Fin 5)) (e : Bool), (A,B,e) ∈ [((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] ∧ (∀ i : Fin 5, (G.graph.Adj (t 5) (t (Fin.castAdd 2 i)) ↔ i ∈ A) ∧ (G.graph.Adj (t 6) (t (Fin.castAdd 2 i)) ↔ i ∈ B)) ∧ (G.graph.Adj (t 5) (t 6) ↔ e = true) := by
  classical
  intro G T u v z hz huv hzuv hT htriangle hcycle
  let A : Finset (Fin 5) := Finset.univ.filter (fun i => G.graph.Adj u (z i))
  let B : Finset (Fin 5) := Finset.univ.filter (fun i => G.graph.Adj v (z i))
  rcases le_total A.card B.card with hAB | hBA
  · exact PaperFour.OrderedPentagon.ordered_pentagon G T u v z
      hz huv hzuv hT htriangle hcycle (by
        first
        | exact hAB
        | convert hAB using 2 <;> ext i <;> simp [A, B])
  · have hzvu : ∀ i, z i ≠ v ∧ z i ≠ u :=
      fun i => ⟨(hzuv i).2, (hzuv i).1⟩
    have hT' : ∀ x, x ∈ T ↔ x = v ∨ x = u ∨ ∃ i, z i = x := by
      intro x
      rw [hT x, or_left_comm]
    exact PaperFour.OrderedPentagon.ordered_pentagon G T v u z
      hz huv.symm hzvu hT' htriangle hcycle (by
        first
        | exact hBA
        | convert hBA using 2 <;> ext i <;> simp [A, B])

end PaperFour.EitherPentagon

#print axioms PaperFour.EitherPentagon.either_pentagon
