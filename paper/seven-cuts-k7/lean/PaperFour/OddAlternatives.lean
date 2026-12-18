import PaperFour.OddWalk
import PaperFour.OddLength
import PaperFour.SimpleOdd
import PaperFour.InducedOdd
import PaperFour.OddCycle5
import PaperFour.OddCycle7

namespace PaperFour.OddAlternatives
open C21 C21.Graph Finset
open scoped Classical
theorem odd_alternatives : ∀ (V : Type) (F : SimpleGraph V) [Fintype V], Fintype.card V = 7 → (∀ a b c : V, F.Adj a b → F.Adj b c → ¬ F.Adj c a) → F.Colorable 2 ∨ (∃ t : Fin 5 → V, Function.Injective t ∧ ∀ i j, F.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i) ∨ (∃ t : Fin 7 → V, Function.Injective t ∧ ∀ i j, F.Adj (t i) (t j) ↔ i+1 = j ∨ j+1 = i) := by
  intro V F inst hcard htriangle
  by_cases hcolor : F.Colorable 2
  · exact Or.inl hcolor
  · obtain ⟨n, z, hodd, hclosed, hedges, hmin⟩ :=
      PaperFour.OddWalk.odd_walk V F hcolor
    have hlength :=
      PaperFour.OddLength.odd_length V F n z hodd hclosed hedges hmin htriangle hcard
    have hinj := PaperFour.SimpleOdd.simple_odd V F n z hodd hclosed hedges hmin
    have hind := PaperFour.InducedOdd.induced_odd V F n z hodd hclosed hedges hmin
    right
    rcases hlength with hfive | hseven
    · subst n
      exact Or.inl (PaperFour.OddCycle5.odd_cycle_5 V F z hinj hind)
    · subst n
      exact Or.inr (PaperFour.OddCycle7.odd_cycle_7 V F z hinj hind)

end PaperFour.OddAlternatives

#print axioms PaperFour.OddAlternatives.odd_alternatives
