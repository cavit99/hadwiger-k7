import PaperFour.RootBothMinor
import PaperFour.ClassBoth3

namespace PaperFour.FinishBoth3
open C21 C21.Graph Finset
open scoped Classical
theorem finish_both_3 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → criterion B f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout rooted criterion E hE
  let L : List (Fin 7 × Fin 7) := [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)]
  have hEL : E = L := by
    rcases List.mem_cons.mp hE with he | he
    · exact he
    · simp at he
  subst E
  dsimp only [L]
  intro hnon hA hB
  refine PaperFour.RootBothMinor.root_both_minor G t A B ht hAB hout
    L [0,1,4,6] [0,2,5,6] hnon ?_ ?_ ?_
  · intro e he
    change e ∈ [(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h <;> subst e <;> decide
  · apply hA 0 1 4 6 2 3 5
    · decide
    · exact Or.inl ⟨by decide, by decide⟩
    · refine ⟨?_, ?_, ?_⟩ <;> decide
  · apply hB 0 2 5 6 1 3 4
    · decide
    · exact Or.inl ⟨by decide, by decide⟩
    · refine ⟨?_, ?_, ?_⟩ <;> decide

end PaperFour.FinishBoth3

#print axioms PaperFour.FinishBoth3.finish_both_3
