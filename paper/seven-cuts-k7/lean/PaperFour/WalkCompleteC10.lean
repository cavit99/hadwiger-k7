import PaperFour.WalkCoverC10
import PaperFour.ExchangeWalkC10
import PaperFour.WalkExhaustive

namespace PaperFour.WalkCompleteC10
open C21 C21.Graph Finset
open scoped Classical
theorem walk_complete_c10 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,2),(1,5),(4,6)],[(0,2),(3,5),(4,6)],[(0,2),(1,6),(3,5)],[(0,2),(1,6),(4,5)],[(0,3),(1,6),(4,5)],[(0,3),(2,6),(4,5)],[(0,3),(1,5),(2,6)],[(0,3),(1,5),(4,6)],[(0,3),(1,5),(2,6)],[(0,4),(1,5),(2,6)],[(0,4),(2,6),(3,5)],[(0,4),(1,6),(3,5)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w hw
  exact PaperFour.WalkExhaustive.walk_exhaustive w _
    (PaperFour.ExchangeWalkC10.exchange_walk_c10 w hw).2.2
    (PaperFour.WalkCoverC10.walk_cover_c10 w hw)

end PaperFour.WalkCompleteC10

#print axioms PaperFour.WalkCompleteC10.walk_complete_c10
