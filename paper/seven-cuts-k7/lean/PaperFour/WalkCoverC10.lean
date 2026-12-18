import PaperFour

namespace PaperFour.WalkCoverC10
open C21 C21.Graph Finset
open scoped Classical
theorem walk_cover_c10 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,2),(1,5),(4,6)],[(0,2),(3,5),(4,6)],[(0,2),(1,6),(3,5)],[(0,2),(1,6),(4,5)],[(0,3),(1,6),(4,5)],[(0,3),(2,6),(4,5)],[(0,3),(1,5),(2,6)],[(0,3),(1,5),(4,6)],[(0,3),(1,5),(2,6)],[(0,4),(1,5),(2,6)],[(0,4),(2,6),(3,5)],[(0,4),(1,6),(3,5)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true := by
  intro w h
  subst w
  decide +kernel

end PaperFour.WalkCoverC10

#print axioms PaperFour.WalkCoverC10.walk_cover_c10
