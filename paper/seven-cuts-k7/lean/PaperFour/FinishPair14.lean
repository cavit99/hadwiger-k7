import PaperFour.RootPairMinor
import PaperFour.ClassPair14

namespace PaperFour.FinishPair14
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_14 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB htAB hconn hcontact rooted criterion E hE
  rcases List.mem_cons.mp hE with hE | hE
  · subst E
    intro f hAdj hCriterion
    rcases ClassPair14.class_pair_14 with
      ⟨⟨h03, h14, htests⟩, h02, hmissing, hincident⟩
    have hnodup : ([0, 1, 3, 4, 2, 5, 6] : List (Fin 7)).Nodup := by decide
    have hroot : rooted A [0, 1, 3, 4] :=
      hCriterion 0 1 3 4 2 5 6 hnodup (Or.inr (Or.inl ⟨h03, h14⟩)) htests
    exact RootPairMinor.root_pair_minor G t A B ht hAB htAB hconn hcontact
      [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 6)]
      [0, 1, 3, 4] 0 2 (by decide) hAdj hroot h02 hmissing hincident
  · simp at hE

end PaperFour.FinishPair14

#print axioms PaperFour.FinishPair14.finish_pair_14
