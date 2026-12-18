import PaperFour.RootCutStrict
import PaperFour.RootCutExits
import PaperFour.FixedExits

namespace PaperFour.TripodSeparations
open C21 C21.Graph Finset
open scoped Classical
theorem tripod_separations : ∀ (G : Graph) (E W : Finset (Fin G.n)), (G.boundary E).card = 7 → W ⊆ G.boundary E → W.card = 4 → (∀ Y ⊆ E, Y.Nonempty → 7 ≤ (G.boundary Y).card) → (∀ Y ⊂ E, 2 ≤ Y.card → W ⊆ G.boundary Y → 7 < (G.boundary Y).card) → let D := G.boundary E \ W; ∀ P Q : Finset (Fin G.n), P ∪ Q = E ∪ D → D ⊆ P → (∀ u ∈ Q \ P, ∀ v ∈ P \ Q, ¬ G.graph.Adj u v) → ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧ (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card) := by
  intro G E W hE hWE hW hbound hstrict
  dsimp only []
  intro P Q hunion hDP hsep
  let D := G.boundary E \ W
  have hD : D.card = 3 := by
    change (G.boundary E \ W).card = 3
    rw [Finset.card_sdiff_of_subset hWE, hE, hW]
  have hcut := PaperFour.RootCutExits.root_cut_exits G E W P Q hunion hDP hsep
  have hexits := PaperFour.FixedExits.fixed_exits G E W hE hWE hW hbound hstrict
  have hle : (G.boundary (Q \ P) \ W).card ≤ (P ∩ Q).card :=
    Finset.card_le_card hcut.2
  constructor
  · intro hne
    exact le_trans (hexits.1 (Q \ P) hcut.1 hne) hle
  · intro hP hQ
    have hproper : Q \ P ⊂ E :=
      PaperFour.RootCutStrict.root_cut_strict G.n E D P Q hD hunion hDP hP
    exact le_trans (hexits.2 (Q \ P) hproper hQ) hle

end PaperFour.TripodSeparations

#print axioms PaperFour.TripodSeparations.tripod_separations
