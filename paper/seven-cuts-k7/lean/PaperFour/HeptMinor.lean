import PaperFour.HeptChoice
import PaperFour.HeptOneSide
import PaperFour.HeptOriented

namespace PaperFour.HeptMinor
open C21 C21.Graph Finset
open scoped Classical
theorem hept_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Z W → Disjoint (X ∪ Y) (Z ∪ W) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hcycle
  dsimp only
  intro hXY hZW hdisj
  have regroup {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ : Prop}
      (h : p₁ ∨ p₂ ∨ p₃ ∨ p₄ ∨ p₅ ∨ p₆ ∨ p₇ ∨ p₈) :
      (p₁ ∨ p₂ ∨ p₃ ∨ p₄ ∨ p₅ ∨ p₆) ∨ (p₇ ∨ p₈) := by
    rcases h with h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇ | h₈
    · exact Or.inl (Or.inl h₁)
    · exact Or.inl (Or.inr (Or.inl h₂))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h₃)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h₄))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₅)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₆)))))
    · exact Or.inr (Or.inl h₇)
    · exact Or.inr (Or.inr h₈)
  rcases regroup (PaperFour.HeptChoice.hept_choice G t X Y hXY) with hXYone | hXYoriented
  · exact PaperFour.HeptOneSide.hept_one_side G t X Y Z W ht hcycle hXY hZW hdisj hXYone
  · rcases regroup (PaperFour.HeptChoice.hept_choice G t Z W hZW) with hZWone | hZWoriented
    · exact PaperFour.HeptOneSide.hept_one_side G t Z W X Y ht hcycle hZW hXY
        hdisj.symm hZWone
    · exact PaperFour.HeptOriented.hept_oriented G t X Y Z W ht hcycle hXY hZW
        hdisj hXYoriented hZWoriented

end PaperFour.HeptMinor

#print axioms PaperFour.HeptMinor.hept_minor
