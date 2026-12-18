import PaperFour

namespace PaperFour.HeptReverse
open C21 C21.Graph Finset
open scoped Classical
theorem hept_reverse : ∀ (G : Graph) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let s := fun i : Fin 7 => t (1-i); Function.Injective s ∧ (∀ i j, G.graphᶜ.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) := by
  intro G t ht hadj
  have hinv : ∀ i : Fin 7, 1 - (1 - i) = i := by decide
  have hrev : ∀ i j : Fin 7,
      ((1 - i) + 1 = 1 - j ∨ (1 - j) + 1 = 1 - i) ↔
        (i + 1 = j ∨ j + 1 = i) := by decide
  refine ⟨?_, ?_⟩
  · intro i j hij
    change t (1 - i) = t (1 - j) at hij
    calc
      i = 1 - (1 - i) := (hinv i).symm
      _ = 1 - (1 - j) := congrArg (fun x : Fin 7 => 1 - x) (ht hij)
      _ = j := hinv j
  · intro i j
    exact (hadj (1 - i) (1 - j)).trans (hrev i j)

end PaperFour.HeptReverse

#print axioms PaperFour.HeptReverse.hept_reverse
