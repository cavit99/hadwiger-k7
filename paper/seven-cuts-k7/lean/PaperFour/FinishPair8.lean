import PaperFour.RootPairMinor
import PaperFour.ClassPair8

namespace PaperFour.FinishPair8
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_8 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hroots hconn hadj
  dsimp only
  intro E hE
  rcases List.mem_cons.mp hE with he | htail
  · subst E
    intro hf hc
    have hrow := ClassPair8.class_pair_8.1
    have hR := hc 0 2 4 6 1 3 5 (by decide)
      (Or.inl ⟨by decide, by decide⟩) (by
        first
        | exact hrow
        | exact hrow.1
        | exact hrow.2
        | exact hrow.1.2
        | exact hrow.2.1
        | refine ⟨?_, ?_, ?_⟩
          · intro h _
            change false = true at h
            cases h
          · intro _ _
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · intro _ h
            change false = true at h
            cases h)
    refine RootPairMinor.root_pair_minor G t A B ht hAB hroots hconn hadj
      [(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] [0,2,4,6] 1 5
      (by decide) hf hR ?_ ?_ ?_
    · rfl
    · first
      | exact hrow.2.1
      | exact hrow.2.2.1
      | intro x y hxu hxv hyu hyv
        fin_cases x <;> fin_cases y <;>
          first
          | rfl
          | exact (hxu rfl).elim
          | exact (hxv rfl).elim
          | exact (hyu rfl).elim
          | exact (hyv rfl).elim
    · first
      | exact hrow.2.2
      | exact hrow.2.2.2
      | intro x hxu hxv
        fin_cases x <;>
          first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | exact (hxu rfl).elim
          | exact (hxv rfl).elim
  · rcases List.mem_cons.mp htail with he | hlast
    · subst E
      intro hf hc
      have hrow := ClassPair8.class_pair_8.2.1
      have hR := hc 0 3 4 6 1 2 5 (by decide)
        (Or.inl ⟨by decide, by decide⟩) (by
          first
          | exact hrow
          | exact hrow.1
          | exact hrow.2
          | exact hrow.1.2
          | exact hrow.2.1
          | refine ⟨?_, ?_, ?_⟩
            · intro h _
              change false = true at h
              cases h
            · intro _ _
              exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · intro _ h
              change false = true at h
              cases h)
      refine RootPairMinor.root_pair_minor G t A B ht hAB hroots hconn hadj
        [(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] [0,3,4,6] 1 5
        (by decide) hf hR ?_ ?_ ?_
      · rfl
      · first
        | exact hrow.2.1
        | exact hrow.2.2.1
        | intro x y hxu hxv hyu hyv
          fin_cases x <;> fin_cases y <;>
            first
            | rfl
            | exact (hxu rfl).elim
            | exact (hxv rfl).elim
            | exact (hyu rfl).elim
            | exact (hyv rfl).elim
      · first
        | exact hrow.2.2
        | exact hrow.2.2.2
        | intro x hxu hxv
          fin_cases x <;>
            first
            | exact Or.inl rfl
            | exact Or.inr rfl
            | exact (hxu rfl).elim
            | exact (hxv rfl).elim
    · rcases List.mem_cons.mp hlast with he | hempty
      · subst E
        intro hf hc
        have hrow := ClassPair8.class_pair_8.2.2
        have hR := hc 0 1 2 4 3 5 6 (by decide)
          (Or.inl ⟨by decide, by decide⟩) (by
            first
            | exact hrow
            | exact hrow.1
            | exact hrow.2
            | exact hrow.1.2
            | exact hrow.2.1
            | refine ⟨?_, ?_, ?_⟩
              · intro h _
                change false = true at h
                cases h
              · intro h _
                change false = true at h
                cases h
              · intro _ h
                change false = true at h
                cases h)
        refine RootPairMinor.root_pair_minor G t A B ht hAB hroots hconn hadj
          [(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] [0,1,2,4] 5 6
          (by decide) hf hR ?_ ?_ ?_
        · rfl
        · first
          | exact hrow.2.1
          | exact hrow.2.2.1
          | intro x y hxu hxv hyu hyv
            fin_cases x <;> fin_cases y <;>
              first
              | rfl
              | exact (hxu rfl).elim
              | exact (hxv rfl).elim
              | exact (hyu rfl).elim
              | exact (hyv rfl).elim
        · first
          | exact hrow.2.2
          | exact hrow.2.2.2
          | intro x hxu hxv
            fin_cases x <;>
              first
              | exact Or.inl rfl
              | exact Or.inr rfl
              | exact (hxu rfl).elim
              | exact (hxv rfl).elim
      · simp at hempty

end PaperFour.FinishPair8

#print axioms PaperFour.FinishPair8.finish_pair_8
