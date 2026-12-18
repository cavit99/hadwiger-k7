import PaperFour.RootBothMinor
import PaperFour.ClassBoth1

namespace PaperFour.FinishBoth1
open C21 C21.Graph Finset
open scoped Classical
theorem finish_both_1 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → criterion B f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout
  dsimp only
  intro E hE hf hA hB
  have hrows :
      E = [(0, 4), (1, 5), (0, 6), (1, 6), (2, 6), (3, 6)] ∨
      E = [(0, 4), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6), (3, 6)] := by
    rcases List.mem_cons.mp hE with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  refine PaperFour.RootBothMinor.root_both_minor G t A B ht hAB hout E
    [0, 3, 4, 6] [1, 2, 5, 6] hf ?_ ?_ ?_
  · intro e he
    rcases hrows with h | h
    · subst E
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h | h | h | h <;> subst e <;> decide
    · subst E
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h | h | h | h | h <;> subst e <;> decide
  · rcases hrows with h | h <;> subst E <;>
      exact hA 0 3 4 6 1 2 5 (by decide)
        (Or.inl ⟨by decide, by decide⟩) ⟨by decide, by decide, by decide⟩
  · rcases hrows with h | h <;> subst E <;>
      exact hB 1 2 5 6 0 3 4 (by decide)
        (Or.inl ⟨by decide, by decide⟩) ⟨by decide, by decide, by decide⟩

end PaperFour.FinishBoth1

#print axioms PaperFour.FinishBoth1.finish_both_1
