import PaperFour.RootPairMinor
import PaperFour.ClassPair5

namespace PaperFour.FinishPair5
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_5 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB htAB hB htB rooted criterion E hE f hf hc
  have hRoot :
      f 0 1 = false → f 4 5 = false → f 2 6 = true →
        f 0 5 = true → f 1 4 = false → rooted A [0,1,4,5] := by
    intro hab hcd hik had hbc
    apply hc 0 1 4 5 2 3 6
    · decide
    · exact Or.inl ⟨hab, hcd⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro h _
        simp [hab] at h
      · intro _ _
        exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl hik), Or.inr (Or.inl had)⟩))
      · intro _ h
        simp [hbc] at h
  have hRows := List.mem_cons.mp hE
  simp only [List.mem_cons] at hRows
  rcases hRows with h | h | h | h <;> first | subst E | simp at h
  all_goals
    refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB htAB hB htB
      _ [0,1,4,5] 4 6 (by decide) hf ?_ ?_ ?_ ?_
    · apply hRoot <;>
        first
        | solve_by_elim (config := { maxDepth := 5 })
            [PaperFour.ClassPair5.class_pair_5, And.left, And.right]
        | decide
    · decide
    · first
      | decide
      | intro x y
        fin_cases x <;> fin_cases y <;> decide
    · intro x _ _
      left
      fin_cases x <;> decide

end PaperFour.FinishPair5

#print axioms PaperFour.FinishPair5.finish_pair_5
