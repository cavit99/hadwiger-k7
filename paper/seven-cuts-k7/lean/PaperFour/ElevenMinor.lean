import PaperFour

namespace PaperFour.ElevenMinor
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_minor : ∀ (G : Graph) (B : Fin 11 → Finset (Fin G.n)), let inc := fun i : Fin 7 => (⟨i.val, by omega⟩ : Fin 11); let touch := fun i j : Fin 11 => (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b); ((∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j))) → ∀ H : SimpleGraph (Fin 11), (∀ i j, H.Adj i j → touch i j) → C21.IsMinor H G.graph := by
  intro G B
  dsimp only
  rintro ⟨hNonempty, hConnected, hDisjoint⟩ H hContact
  refine ⟨{ bag := fun i x => x ∈ B i
            inhabited := ?_
            exclusive := ?_
            connected := ?_
            contact := ?_ }⟩
  · intro i
    obtain ⟨x, hx⟩ := hNonempty i
    exact ⟨x, hx⟩
  · intro i j x hi hj
    by_contra hne
    exact Finset.disjoint_left.mp (hDisjoint i j hne) hi hj
  · intro i x y hx hy
    exact hConnected i x hx y hy
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := hContact i j hij
    first
    | exact ⟨a, ha, b, hb, hab⟩
    | refine ⟨a, b, ?_⟩
      solve_by_elim only [And.intro, ha, hb, hab]

end PaperFour.ElevenMinor

#print axioms PaperFour.ElevenMinor.eleven_minor
