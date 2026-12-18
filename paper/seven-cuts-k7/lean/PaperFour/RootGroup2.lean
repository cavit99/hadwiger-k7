import PaperFour.FinishPair9
import PaperFour.FinishPair10
import PaperFour.FinishPair11
import PaperFour.FinishPair12

namespace PaperFour.RootGroup2
open C21 C21.Graph Finset
open scoped Classical
theorem root_group_2 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ ([([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → criterion B f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout hconn hreach
  dsimp only
  intro E hE hAdj hA _hB
  let rows9 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)],
     [(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)],
     [(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)]]
  let rows10 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)],
     [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)],
     [(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)]]
  let rows11 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)],
     [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)],
     [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)]]
  let rows12 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)],
     [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)],
     [(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)]]
  have hAll : E ∈ rows9 ++ (rows10 ++ (rows11 ++ rows12)) := hE
  have hSplit : E ∈ rows9 ∨ E ∈ rows10 ++ (rows11 ++ rows12) :=
    List.mem_append.mp hAll
  rcases hSplit with h9 | hRest
  · exact PaperFour.FinishPair9.finish_pair_9 G t A B ht hAB hout hconn hreach
      E h9 hAdj hA
  · have hSplit : E ∈ rows10 ∨ E ∈ rows11 ++ rows12 :=
      List.mem_append.mp hRest
    rcases hSplit with h10 | hRest
    · exact PaperFour.FinishPair10.finish_pair_10 G t A B ht hAB hout hconn hreach
        E h10 hAdj hA
    · have hSplit : E ∈ rows11 ∨ E ∈ rows12 :=
        List.mem_append.mp hRest
      rcases hSplit with h11 | h12
      · exact PaperFour.FinishPair11.finish_pair_11 G t A B ht hAB hout hconn hreach
          E h11 hAdj hA
      · exact PaperFour.FinishPair12.finish_pair_12 G t A B ht hAB hout hconn hreach
          E h12 hAdj hA

end PaperFour.RootGroup2

#print axioms PaperFour.RootGroup2.root_group_2
