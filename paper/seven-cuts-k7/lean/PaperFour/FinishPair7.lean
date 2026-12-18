import PaperFour.RootPairMinor
import PaperFour.ClassPair7

namespace PaperFour.FinishPair7
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_7 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout hconn hadj rooted criterion E hE
  have cert := by
    first
    | exact PaperFour.ClassPair7.class_pair_7
    | exact PaperFour.class_pair_7
    | exact class_pair_7
  rcases List.mem_cons.mp hE with hE | hE
  · subst E
    intro f hf hc
    have hcert := cert.1
    have hR : rooted A [1, 2, 5, 6] := by
      refine hc 1 2 5 6 0 3 4 (by decide) (Or.inl ⟨rfl, rfl⟩) ?_
      first
      | exact hcert.1
      | exact hcert.2.1
      | exact hcert.2.2.1
      | refine ⟨?_, ?_, ?_⟩
        · intro h _
          change false = true at h
          cases h
        · intro _ _
          exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
        · intro _ _
          exact Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩))
    refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB hout hconn hadj
      [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] [1,2,5,6]
      0 1 (by decide) hf hR ?_ ?_ ?_
    all_goals
      first
      | exact hcert.1
      | exact hcert.2.1
      | exact hcert.2.2
      | exact hcert.2.2.1
      | exact hcert.2.2.2
      | exact hcert.2.2.2.1
      | exact hcert.2.2.2.2
      | decide
  · rcases List.mem_cons.mp hE with hE | hE
    · subst E
      intro f hf hc
      have hcert := cert.2.1
      have hR : rooted A [0, 1, 4, 5] := by
        refine hc 0 1 4 5 2 3 6 (by decide) (Or.inl ⟨rfl, rfl⟩) ?_
        first
        | exact hcert.1
        | exact hcert.2.1
        | exact hcert.2.2.1
        | refine ⟨?_, ?_, ?_⟩
          · intro h _
            change false = true at h
            cases h
          · intro _ _
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · intro _ _
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB hout hconn hadj
        [(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] [0,1,4,5]
        2 6 (by decide) hf hR ?_ ?_ ?_
      all_goals
        first
        | exact hcert.1
        | exact hcert.2.1
        | exact hcert.2.2
        | exact hcert.2.2.1
        | exact hcert.2.2.2
        | exact hcert.2.2.2.1
        | exact hcert.2.2.2.2
        | decide
    · rcases List.mem_cons.mp hE with hE | hE
      · subst E
        intro f hf hc
        have hcert := cert.2.2
        have hR : rooted A [1, 2, 5, 6] := by
          refine hc 1 2 5 6 0 3 4 (by decide) (Or.inl ⟨rfl, rfl⟩) ?_
          first
          | exact hcert.1
          | exact hcert.2.1
          | exact hcert.2.2.1
          | refine ⟨?_, ?_, ?_⟩
            · intro h _
              change false = true at h
              cases h
            · intro _ _
              exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · intro _ _
              exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        refine PaperFour.RootPairMinor.root_pair_minor G t A B ht hAB hout hconn hadj
          [(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] [1,2,5,6]
          0 3 (by decide) hf hR ?_ ?_ ?_
        all_goals
          first
          | exact hcert.1
          | exact hcert.2.1
          | exact hcert.2.2
          | exact hcert.2.2.1
          | exact hcert.2.2.2
          | exact hcert.2.2.2.1
          | exact hcert.2.2.2.2
          | decide
      · simp at hE

end PaperFour.FinishPair7

#print axioms PaperFour.FinishPair7.finish_pair_7
