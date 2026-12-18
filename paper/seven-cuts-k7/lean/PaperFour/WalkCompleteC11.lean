import PaperFour.WalkCoverC11
import PaperFour.ExchangeWalkC11
import PaperFour.WalkExhaustive

namespace PaperFour.WalkCompleteC11
open C21 C21.Graph Finset
open scoped Classical
theorem walk_complete_c11 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,5)],[(0,4),(2,5),(3,6)],[(0,1),(2,5),(3,6)],[(0,1),(2,5),(4,6)],[(1,3),(2,5),(4,6)],[(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)],[(0,4),(2,5),(3,6)],[(0,4),(1,5),(3,6)],[(1,5),(2,4),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ (w.map List.toFinset).toFinset := by
  intro w hw
  exact PaperFour.WalkExhaustive.walk_exhaustive w _
    (PaperFour.ExchangeWalkC11.exchange_walk_c11 w hw).2.2
    (PaperFour.WalkCoverC11.walk_cover_c11 w hw)

end PaperFour.WalkCompleteC11

#print axioms PaperFour.WalkCompleteC11.walk_complete_c11
