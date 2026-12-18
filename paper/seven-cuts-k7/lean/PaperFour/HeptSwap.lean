import PaperFour

namespace PaperFour.HeptSwap
open C21 C21.Graph Finset
open scoped Classical
theorem hept_swap : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Finset (Fin G.n)), let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Y X := by
  intro G t X Y
  dsimp only
  rintro ⟨hX, hY, hdisj, hedge, hboth, heither⟩
  refine ⟨hY, hX, hdisj.symm, ?_, ?_, ?_⟩
  · rcases hedge with ⟨a, ha, b, hb, hab⟩
    exact ⟨b, hb, a, ha, hab.symm⟩
  · intro i hi
    exact (hboth i hi).symm
  · intro i hi
    exact (heither i hi).symm

end PaperFour.HeptSwap

#print axioms PaperFour.HeptSwap.hept_swap
