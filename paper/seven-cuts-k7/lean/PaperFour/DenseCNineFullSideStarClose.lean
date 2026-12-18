import PaperFour.DenseFullSideStarPairMinor
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.DenseCNineFullSideStarClose
open C21 C21.Graph Finset
open scoped Classical
theorem dense_cnine_full_side_star_close : ∀ (G : Graph) (T A B : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → T.card = 7 → PaperFour.Cut G T → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let E : List (Fin 7 × Fin 7) := [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]; (∀ i j, i ≠ j → ((E.contains (i,j) || E.contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → False := by
  intro G T A B t hcrit hT hcut ht _ hAB hout hconnA hconnB hA hB
  let E : List (Fin 7 × Fin 7) :=
    [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
  let missing (i j : Fin 7) : Bool := E.contains (i,j) || E.contains (j,i)
  change (∀ i j : Fin 7, i ≠ j →
    (missing i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → False
  intro hE
  have edge (i j : Fin 7) (hij : i ≠ j) (he : missing i j = false) :
      G.graph.Adj (t i) (t j) := by
    by_contra hn
    have hm : missing i j = true := (hE i j hij).2 hn
    simp [he] at hm
  have hpair : missing 1 2 = false := by
    dsimp only [missing, E] <;> decide
  have hremaining : ∀ i j : Fin 7, i ≠ j → i ≠ 1 → i ≠ 2 →
      j ≠ 1 → j ≠ 2 → i = 6 ∨ j = 6 ∨ missing i j = false := by
    dsimp only [missing, E] <;> decide
  have hseesPair : ∀ i : Fin 7, i ≠ 1 → i ≠ 2 →
      i = 6 ∨ missing i 1 = false ∨ missing i 2 = false := by
    dsimp only [missing, E] <;> decide
  apply PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T hcrit hT hcut
  refine PaperFour.DenseFullSideStarPairMinor.dense_full_side_star_pair_minor
    G t A B 6 1 2 ht hAB hout hconnA hconnB hA hB (by decide)
    (edge 1 2 (by decide) hpair) ?_ ?_
  · intro i j hij hi1 hi2 hj1 hj2
    change i = 6 ∨ j = 6 ∨ G.graph.Adj (t i) (t j)
    rcases hremaining i j hij hi1 hi2 hj1 hj2 with hi | hj | he
    · exact Or.inl hi
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (edge i j hij he))
  · intro i hi1 hi2
    change (i = 6 ∨ (1 : Fin 7) = 6 ∨ G.graph.Adj (t i) (t 1)) ∨
      (i = 6 ∨ (2 : Fin 7) = 6 ∨ G.graph.Adj (t i) (t 2))
    rcases hseesPair i hi1 hi2 with hi | he | he
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr (Or.inr (edge i 1 hi1 he)))
    · exact Or.inr (Or.inr (Or.inr (edge i 2 hi2 he)))

end PaperFour.DenseCNineFullSideStarClose

#print axioms PaperFour.DenseCNineFullSideStarClose.dense_cnine_full_side_star_close
