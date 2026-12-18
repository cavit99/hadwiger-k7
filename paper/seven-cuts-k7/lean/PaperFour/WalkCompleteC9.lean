import PaperFour.WalkCoverC9
import PaperFour.ExchangeWalkC9
import PaperFour.WalkExhaustive

namespace PaperFour.WalkCompleteC9
open C21 C21.Graph Finset
open scoped Classical
theorem walk_complete_c9 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,2),(1,3),(4,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,4),(5,6)],[(0,2),(1,4),(3,6)],[(0,2),(1,5),(3,6)],[(0,2),(1,5),(4,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w hw
  dsimp only
  exact PaperFour.WalkExhaustive.walk_exhaustive w _
    (PaperFour.ExchangeWalkC9.exchange_walk_c9 w hw).2.2
    (PaperFour.WalkCoverC9.walk_cover_c9 w hw)

end PaperFour.WalkCompleteC9

#print axioms PaperFour.WalkCompleteC9.walk_complete_c9
