import PaperFour.FinishPair1
import PaperFour.FinishPair2
import PaperFour.FinishPair3
import PaperFour.FinishPair4

namespace PaperFour.RootGroup0
open C21 C21.Graph Finset
open scoped Classical
theorem root_group_0 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ ([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → criterion B f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout hconn hadj rooted criterion E hE f hf hA hB
  let rows1 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,5),(2,6)], [(0,4),(1,5),(0,6),(2,6)], [(0,4),(1,5),(2,6),(3,6)]]
  let rows2 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,5),(0,6),(1,6),(2,6)], [(0,4),(1,5),(0,6),(2,6),(3,6)],
     [(0,4),(1,5),(2,5),(1,6),(2,6)]]
  let rows3 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,5),(2,5),(1,6),(3,6)], [(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)],
     [(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)]]
  let rows4 : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)], [(0,4),(0,5),(1,5),(0,6),(2,6)],
     [(0,4),(0,5),(1,5),(1,6),(2,6)]]
  change E ∈ rows1 ++ (rows2 ++ (rows3 ++ rows4)) at hE
  have hsplit1 : E ∈ rows1 ∨ E ∈ rows2 ++ (rows3 ++ rows4) :=
    List.mem_append.mp hE
  cases hsplit1 with
  | inl h1 =>
      exact PaperFour.FinishPair1.finish_pair_1 G t A B ht hAB hout hconn hadj E h1 hf hA
  | inr h234 =>
      have hsplit2 : E ∈ rows2 ∨ E ∈ rows3 ++ rows4 :=
        List.mem_append.mp h234
      cases hsplit2 with
      | inl h2 =>
          exact PaperFour.FinishPair2.finish_pair_2 G t A B ht hAB hout hconn hadj E h2 hf hA
      | inr h34 =>
          have hsplit3 : E ∈ rows3 ∨ E ∈ rows4 :=
            List.mem_append.mp h34
          cases hsplit3 with
          | inl h3 =>
              apply PaperFour.FinishPair3.finish_pair_3 G t A B ht hAB hout hconn hadj E h3 hf <;>
                assumption
          | inr h4 =>
              apply PaperFour.FinishPair4.finish_pair_4 G t A B ht hAB hout hconn hadj E h4 hf <;>
                assumption

end PaperFour.RootGroup0

#print axioms PaperFour.RootGroup0.root_group_0
