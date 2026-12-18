import PaperFour.ExitBudget

namespace PaperFour.FixedExits
open C21 C21.Graph Finset
open scoped Classical
theorem fixed_exits : ∀ (G : Graph) (E W : Finset (Fin G.n)), (G.boundary E).card = 7 → W ⊆ G.boundary E → W.card = 4 → (∀ Y ⊆ E, Y.Nonempty → 7 ≤ (G.boundary Y).card) → (∀ Y ⊂ E, 2 ≤ Y.card → W ⊆ G.boundary Y → 7 < (G.boundary Y).card) → let exits := fun Y => G.boundary Y \ W; (∀ Y ⊆ E, Y.Nonempty → 3 ≤ (exits Y).card) ∧ (∀ Y ⊂ E, 2 ≤ Y.card → 4 ≤ (exits Y).card) := by
  intro G E W _hE _hWE hW hbound hmin
  dsimp only
  constructor
  · intro Y hY hne
    exact (PaperFour.ExitBudget.exit_budget G.n (G.boundary Y) W
      (hbound Y hY hne) hW).1
  · intro Y hY hcard
    have hsub : Y ⊆ E := by
      first
      | exact hY.1
      | exact le_of_lt (show Y < E from hY)
      | exact (Finset.ssubset_iff_subset_ne.mp hY).1
    have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hbudget := PaperFour.ExitBudget.exit_budget G.n (G.boundary Y) W
      (hbound Y hsub hne) hW
    by_contra h
    have hle : (G.boundary Y \ W).card ≤ 3 := by omega
    obtain ⟨heq, hWY⟩ := hbudget.2 hle
    have hlt := hmin Y hY hcard hWY
    omega

end PaperFour.FixedExits

#print axioms PaperFour.FixedExits.fixed_exits
