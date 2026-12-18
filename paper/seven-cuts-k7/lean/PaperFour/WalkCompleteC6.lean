import PaperFour.WalkCoverC6
import PaperFour.ExchangeWalkC6
import PaperFour.WalkExhaustive

namespace PaperFour.WalkCompleteC6
open C21 C21.Graph Finset
open scoped Classical
theorem walk_complete_c6 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,3),(4,6)],[(1,3),(2,5),(4,6)],[(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w hw
  dsimp only
  exact PaperFour.WalkExhaustive.walk_exhaustive w _
    (PaperFour.ExchangeWalkC6.exchange_walk_c6 w hw).2.2
    (PaperFour.WalkCoverC6.walk_cover_c6 w hw)

end PaperFour.WalkCompleteC6

#print axioms PaperFour.WalkCompleteC6.walk_complete_c6
