import PaperFour.RootPairMinor
import PaperFour.ClassPair11

namespace PaperFour.FinishPair11
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_11 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hroots hconn htouch
  try dsimp only
  intro E hE
  try dsimp only
  intro hgraph hcriterion
  have hfinish := RootPairMinor.root_pair_minor G t A B ht hAB hroots hconn htouch
  first
  | have hclass := PaperFour.ClassPair11.class_pair_11
  | have hclass := class_pair_11
  | skip
  rcases List.mem_cons.mp hE with hE | hE
  · subst E
    try have hrow := hclass.1
    refine hfinish [(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)]
      [0,1,4,5] 4 6 (by decide) hgraph ?_ ?_ ?_ ?_
    · refine hcriterion 0 1 4 5 2 3 6 (by decide) (Or.inl ⟨by decide, by decide⟩) ?_
      first
      | solve_by_elim only [hrow, And.left, And.right]
      | refine ⟨?_, ?_, ?_⟩
        all_goals first | solve_by_elim only [hrow, And.left, And.right] | decide
    · first | solve_by_elim only [hrow, And.left, And.right] | decide
    · first
      | solve_by_elim only [hrow, And.left, And.right]
      | decide
      | intro x y
        fin_cases x <;> fin_cases y <;> decide
    · first
      | solve_by_elim only [hrow, And.left, And.right]
      | decide
      | intro x
        fin_cases x <;> decide
  · rcases List.mem_cons.mp hE with hE | hE
    · subst E
      try have hrow := hclass.2.1
      refine hfinish [(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)]
        [0,3,5,6] 2 4 (by decide) hgraph ?_ ?_ ?_ ?_
      · refine hcriterion 0 3 5 6 1 2 4 (by decide) (Or.inl ⟨by decide, by decide⟩) ?_
        first
        | solve_by_elim only [hrow, And.left, And.right]
        | refine ⟨?_, ?_, ?_⟩
          all_goals first | solve_by_elim only [hrow, And.left, And.right] | decide
      · first | solve_by_elim only [hrow, And.left, And.right] | decide
      · first
        | solve_by_elim only [hrow, And.left, And.right]
        | decide
        | intro x y
          fin_cases x <;> fin_cases y <;> decide
      · first
        | solve_by_elim only [hrow, And.left, And.right]
        | decide
        | intro x
          fin_cases x <;> decide
    · rcases List.mem_cons.mp hE with hE | hE
      · subst E
        try have hrow := hclass.2.2
        refine hfinish [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)]
          [0,1,4,5] 5 6 (by decide) hgraph ?_ ?_ ?_ ?_
        · refine hcriterion 0 1 4 5 2 3 6 (by decide) (Or.inl ⟨by decide, by decide⟩) ?_
          first
          | solve_by_elim only [hrow, And.left, And.right]
          | refine ⟨?_, ?_, ?_⟩
            all_goals first | solve_by_elim only [hrow, And.left, And.right] | decide
        · first | solve_by_elim only [hrow, And.left, And.right] | decide
        · first
          | solve_by_elim only [hrow, And.left, And.right]
          | decide
          | intro x y
            fin_cases x <;> fin_cases y <;> decide
        · first
          | solve_by_elim only [hrow, And.left, And.right]
          | decide
          | intro x
            fin_cases x <;> decide
      · simp at hE

end PaperFour.FinishPair11

#print axioms PaperFour.FinishPair11.finish_pair_11
