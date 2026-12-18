import PaperFour

namespace PaperFour.WalkCoverC11
open C21 C21.Graph Finset
open scoped Classical
theorem walk_cover_c11 : ∀ (w : List (List (Fin 7 × Fin 7))), w = ([[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,5)],[(0,4),(2,5),(3,6)],[(0,1),(2,5),(3,6)],[(0,1),(2,5),(4,6)],[(1,3),(2,5),(4,6)],[(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)],[(0,4),(2,5),(3,6)],[(0,4),(1,5),(3,6)],[(1,5),(2,4),(3,6)]] : List (List (Fin 7 × Fin 7))) → let E := ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true := by
  intro w h
  subst w
  first
  | decide +kernel
  | dsimp only
    repeat' first
      | decide +kernel
      | rw [List.all_cons, Bool.and_eq_true]; constructor

end PaperFour.WalkCoverC11

#print axioms PaperFour.WalkCoverC11.walk_cover_c11
