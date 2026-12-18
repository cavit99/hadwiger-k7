import PaperFour.OddAlternatives
import PaperFour.ColourToShores

namespace PaperFour.HostAlternatives
open C21 C21.Graph Finset
open scoped Classical
theorem host_alternatives : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∃ R C : Finset (Fin G.n), Disjoint R C ∧ R ∪ C = T ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) ∧ (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)) ∨ (∃ z : Fin 5 → Fin G.n, Function.Injective z ∧ (∀ i, z i ∈ T) ∧ (∀ i j : Fin 5, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i))) ∨ (∃ z : Fin 7 → Fin G.n, Function.Injective z ∧ (∀ i, z i ∈ T) ∧ (∀ i j : Fin 7, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i))) := by
  classical
  intro G T hT htriangle
  let F := SimpleGraph.induce (↑T : Set (Fin G.n)) G.graph
  have hcard : Fintype.card (↑T : Set (Fin G.n)) = 7 := by
    have sameCard {U : Type} (I J : Fintype U) :
        @Fintype.card U I = @Fintype.card U J :=
      @Fintype.card_congr U U I J (Equiv.refl U)
    first
    | exact (sameCard _ _).trans ((Fintype.card_coe T).trans hT)
    | exact (sameCard _ _).trans ((Fintype.card_coe (s := T)).trans hT)
  have htriangleF : ∀ a b c, F.Adj a b → F.Adj b c → ¬ F.Adj c a := by
    intro a b c hab hbc hca
    exact htriangle a.val b.val c.val hab hbc hca
  rcases PaperFour.OddAlternatives.odd_alternatives _ F hcard htriangleF with
    hcolour | ⟨t, ht, hcycle⟩ | ⟨t, ht, hcycle⟩
  · exact Or.inl (PaperFour.ColourToShores.colour_to_shores G T hcolour)
  · refine Or.inr (Or.inl ⟨fun i => (t i).val, ?_, ?_, ?_⟩)
    · intro i j hij
      exact ht (Subtype.ext hij)
    · intro i
      exact (t i).property
    · intro i j
      exact hcycle i j
  · refine Or.inr (Or.inr ⟨fun i => (t i).val, ?_, ?_, ?_⟩)
    · intro i j hij
      exact ht (Subtype.ext hij)
    · intro i
      exact (t i).property
    · intro i j
      exact hcycle i j

end PaperFour.HostAlternatives

#print axioms PaperFour.HostAlternatives.host_alternatives
