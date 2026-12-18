import PaperFour.WalkCoverC8
import PaperFour.ExchangeWalkC8
import PaperFour.WalkExhaustive

namespace PaperFour.WalkCompleteC8
open C21 C21.Graph Finset
open scoped Classical
theorem walk_complete_c8 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,4),(2,6)],[(0,5),(1,4),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)); ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w hw
  exact PaperFour.WalkExhaustive.walk_exhaustive w _
    (PaperFour.ExchangeWalkC8.exchange_walk_c8 w hw).2.2
    (PaperFour.WalkCoverC8.walk_cover_c8 w hw)

end PaperFour.WalkCompleteC8

#print axioms PaperFour.WalkCompleteC8.walk_complete_c8
