import PaperFour

namespace PaperFour.ExchangeWalkC12
open C21 C21.Graph Finset
open scoped Classical
theorem exchange_walk_c12 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,2),(1,4),(3,6)],[(0,2),(1,4),(5,6)],[(0,3),(1,4),(5,6)],[(0,3),(1,2),(5,6)],[(0,3),(1,2),(4,6)],[(0,3),(2,5),(4,6)],[(0,3),(1,4),(2,5)],[(1,4),(2,5),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); w ≠ [] ∧ (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true ∧ w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true := by
  intro w hw
  subst w
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end PaperFour.ExchangeWalkC12

#print axioms PaperFour.ExchangeWalkC12.exchange_walk_c12
