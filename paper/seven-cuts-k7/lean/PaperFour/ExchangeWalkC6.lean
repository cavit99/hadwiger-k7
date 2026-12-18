import PaperFour

namespace PaperFour.ExchangeWalkC6
open C21 C21.Graph Finset
open scoped Classical
theorem exchange_walk_c6 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,3),(4,6)],[(1,3),(2,5),(4,6)],[(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); w ≠ [] ∧ (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true ∧ w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true := by
  intro w hw
  subst w
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end PaperFour.ExchangeWalkC6

#print axioms PaperFour.ExchangeWalkC6.exchange_walk_c6
