import PaperFour.PairWitness
import PaperFour.PairMinor
import PaperFour.NoSeven

namespace PaperFour.NoPair
open C21 C21.Graph Finset
open scoped Classical
theorem no_pair_component : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T →
    u ≠ v → u ∉ T → v ∉ T →
    (∀ x, Within G.graph (fun z => z ∉ T) u x ↔ x = u ∨ x = v) →
    False := by
  intro G T u v hC hK hT hCut huv hu hv hW
  exact NoSeven.exclude_clique_minor G hC hK
    (PairMinor.pair_minor G T u v hC hK hT hCut huv hu hv hW
      (PairWitness.pair_witness G T u v hC hK hT hCut huv hu hv hW))

end PaperFour.NoPair

#print axioms PaperFour.NoPair.no_pair_component
