import PaperFour.RootPairMinor
import PaperFour.ClassPair2

namespace PaperFour.FinishPair2
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_2 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB htAB hconn htouch
  dsimp only
  intro E hE hf hc
  rcases List.mem_cons.mp hE with hE | hE
  · subst E
    refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB htAB hconn htouch
      [(0,4),(1,5),(0,6),(1,6),(2,6)] [0,2,4,6] 1 2 (by decide) hf ?_ ?_ ?_ ?_
    · refine hc 0 2 4 6 1 3 5 (by decide) (Or.inl ⟨rfl, rfl⟩) ?_
      have hrow := PaperFour.ClassPair2.class_pair_2.1
      first
      | exact hrow
      | try casesm* _ ∧ _
        refine ⟨?_, ?_, ?_⟩
        · first
          | assumption
          | intro hab _
            have h : false = true := hab
            cases h
        · first
          | assumption
          | intro _ _
            exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
        · first
          | assumption
          | intro _ hbc
            have h : false = true := hbc
            cases h
    · rfl
    · intro x y hxu hxv hyu hyv
      fin_cases x <;> fin_cases y <;>
        first
        | rfl
        | exact (hxu rfl).elim
        | exact (hxv rfl).elim
        | exact (hyu rfl).elim
        | exact (hyv rfl).elim
    · intro x _ _
      right
      fin_cases x <;> rfl
  · rcases List.mem_cons.mp hE with hE | hE
    · subst E
      refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB htAB hconn htouch
        [(0,4),(1,5),(0,6),(2,6),(3,6)] [0,2,4,6] 1 3 (by decide) hf ?_ ?_ ?_ ?_
      · refine hc 0 2 4 6 1 3 5 (by decide) (Or.inl ⟨rfl, rfl⟩) ?_
        have hrow := PaperFour.ClassPair2.class_pair_2.2.1
        first
        | exact hrow
        | try casesm* _ ∧ _
          refine ⟨?_, ?_, ?_⟩
          · first
            | assumption
            | intro hab _
              have h : false = true := hab
              cases h
          · first
            | assumption
            | intro _ _
              exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
          · first
            | assumption
            | intro _ hbc
              have h : false = true := hbc
              cases h
      · rfl
      · intro x y hxu hxv hyu hyv
        fin_cases x <;> fin_cases y <;>
          first
          | rfl
          | exact (hxu rfl).elim
          | exact (hxv rfl).elim
          | exact (hyu rfl).elim
          | exact (hyv rfl).elim
      · intro x _ _
        fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
    · rcases List.mem_cons.mp hE with hE | hE
      · subst E
        refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB htAB hconn htouch
          [(0,4),(1,5),(2,5),(1,6),(2,6)] [1,2,5,6] 0 3 (by decide) hf ?_ ?_ ?_ ?_
        · refine hc 1 2 5 6 0 3 4 (by decide) (Or.inl ⟨rfl, rfl⟩) ?_
          have hrow := PaperFour.ClassPair2.class_pair_2.2.2
          first
          | exact hrow
          | try casesm* _ ∧ _
            refine ⟨?_, ?_, ?_⟩
            · first
              | assumption
              | intro hab _
                have h : false = true := hab
                cases h
            · first
              | assumption
              | intro _ _
                exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
            · first
              | assumption
              | intro _ _
                exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
        · rfl
        · intro x y hxu hxv hyu hyv
          fin_cases x <;> fin_cases y <;>
            first
            | rfl
            | exact (hxu rfl).elim
            | exact (hxv rfl).elim
            | exact (hyu rfl).elim
            | exact (hyv rfl).elim
        · intro x _ _
          right
          fin_cases x <;> rfl
      · simp at hE

end PaperFour.FinishPair2

#print axioms PaperFour.FinishPair2.finish_pair_2
