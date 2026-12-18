import PaperFour.WalkCoverC12
import PaperFour.ExchangeWalkC12
import PaperFour.WalkExhaustive

namespace PaperFour.WalkCompleteC12
open C21 C21.Graph Finset
open scoped Classical
theorem walk_complete_c12 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,2),(1,4),(3,6)],[(0,2),(1,4),(5,6)],[(0,3),(1,4),(5,6)],[(0,3),(1,2),(5,6)],[(0,3),(1,2),(4,6)],[(0,3),(2,5),(4,6)],[(0,3),(1,4),(2,5)],[(1,4),(2,5),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w hw
  exact WalkExhaustive.walk_exhaustive w _
    (ExchangeWalkC12.exchange_walk_c12 w hw).2.2
    (WalkCoverC12.walk_cover_c12 w hw)

end PaperFour.WalkCompleteC12

#print axioms PaperFour.WalkCompleteC12.walk_complete_c12
