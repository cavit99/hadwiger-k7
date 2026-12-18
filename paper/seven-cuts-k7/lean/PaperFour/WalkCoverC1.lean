import PaperFour

namespace PaperFour.WalkCoverC1
open C21 C21.Graph Finset
open scoped Classical
theorem walk_cover_c1 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,4),(1,2),(3,6)],[(0,4),(1,2),(5,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,6)],[(0,4),(1,5),(2,6)],[(0,4),(1,5),(3,6)],[(0,4),(1,5),(2,6)],[(0,4),(1,3),(2,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)],[(0,5),(1,2),(4,6)],[(0,5),(1,2),(3,6)],[(0,5),(1,4),(3,6)],[(0,5),(1,4),(2,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true := by
  intro w h
  subst w
  dsimp only
  repeat
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · decide +kernel
  decide +kernel

end PaperFour.WalkCoverC1

#print axioms PaperFour.WalkCoverC1.walk_cover_c1
