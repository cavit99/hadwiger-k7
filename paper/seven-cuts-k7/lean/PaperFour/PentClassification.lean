import PaperFour.PentBatch1
import PaperFour.EitherPentagon
import PaperFour.PentagonEncoding

namespace PaperFour.PentClassification
open C21 C21.Graph Finset
open scoped Classical
theorem pent_classification : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n) (z : Fin 5 → Fin G.n), Function.Injective z → u ≠ v → (∀ i, z i ≠ u ∧ z i ≠ v) → (∀ x, x ∈ T ↔ x = u ∨ x = v ∨ ∃ i, z i = x) → (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∀ i j : Fin 5, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i)) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ ∃ E ∈ ([([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j) := by
  intro G T u v z hz huv havoid hT htriangle hcycle
  obtain ⟨t, ht, htT, htCycle, A, B, e, hcase, htExtra, ht56⟩ :=
    PaperFour.EitherPentagon.either_pentagon G T u v z hz huv havoid hT htriangle hcycle
  obtain ⟨E, hE, hECycle, hEExtra, hE56, hE55, hE66⟩ :=
    PaperFour.PentBatch1.pent_batch_1 A B e hcase
  refine ⟨t, ht, htT, E, hE, ?_⟩
  let f (i j : Fin 7) : Prop := (E.contains (i,j) || E.contains (j,i)) = true
  change ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j)
  have indexCases (i : Fin 7) :
      (∃ a : Fin 5, Fin.castAdd 2 a = i) ∨ i = 5 ∨ i = 6 := by
    by_cases hi : i.val < 5
    · exact Or.inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · right
      have hb := i.isLt
      by_cases h5 : i.val = 5
      · exact Or.inl (Fin.ext h5)
      · apply Or.inr
        apply Fin.ext
        change i.val = 6
        omega
  have reverseEdge (i j : Fin 7) (h : f j i ↔ G.graph.Adj (t j) (t i)) :
      f i j ↔ G.graph.Adj (t i) (t j) := by
    have hf : f i j ↔ f j i := by
      simp only [f, Bool.or_comm]
    exact hf.trans (h.trans ⟨fun h' => h'.symm, fun h' => h'.symm⟩)
  have edge5 (a : Fin 5) : f 5 (Fin.castAdd 2 a) ↔
      G.graph.Adj (t 5) (t (Fin.castAdd 2 a)) :=
    ((hEExtra a).1).trans ((htExtra a).1).symm
  have edge6 (a : Fin 5) : f 6 (Fin.castAdd 2 a) ↔
      G.graph.Adj (t 6) (t (Fin.castAdd 2 a)) :=
    ((hEExtra a).2).trans ((htExtra a).2).symm
  have edge56 : f 5 6 ↔ G.graph.Adj (t 5) (t 6) := hE56.trans ht56.symm
  have noLoop (i : Fin 7) : ¬ G.graph.Adj (t i) (t i) :=
    fun h => htriangle (t i) (t i) (t i) h h h
  intro i j
  rcases indexCases i with ⟨a, rfl⟩ | rfl | rfl <;>
    rcases indexCases j with ⟨b, rfl⟩ | rfl | rfl
  · exact (hECycle a b).trans (htCycle a b).symm
  · exact reverseEdge _ _ (edge5 a)
  · exact reverseEdge _ _ (edge6 a)
  · exact edge5 b
  · exact ⟨fun h => (hE55 h).elim, fun h => (noLoop 5 h).elim⟩
  · exact edge56
  · exact edge6 b
  · exact reverseEdge _ _ edge56
  · exact ⟨fun h => (hE66 h).elim, fun h => (noLoop 6 h).elim⟩

end PaperFour.PentClassification

#print axioms PaperFour.PentClassification.pent_classification
