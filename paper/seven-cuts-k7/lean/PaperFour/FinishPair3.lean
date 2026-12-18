import PaperFour.RootPairMinor
import PaperFour.ClassPair3

namespace PaperFour.FinishPair3
open C21 C21.Graph Finset
open scoped Classical
theorem finish_pair_3 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let criterion := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => ∀ a b c d i j k : Fin 7, let R := [a,b,c,d]; [a,b,c,d,i,j,k].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧ (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧ (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) → rooted U R; ∀ E ∈ [([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → criterion A f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hroots hconn hadj rooted criterion E hE f hf hc
  have finish {a b c d i j k u v : Fin 7}
      (tests :
        let R := [a, b, c, d]
        (f a b = true → f c d = true →
          (f i j = true ∧ R.any (f k) = true) ∨
          (f i k = true ∧ R.any (f j) = true) ∨
          (f j k = true ∧ R.any (f i) = true) ∨
          ((f i j = true ∨ f i k = true ∨ f j k = true) ∧
            (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧
        (f a c = true → f b d = true →
          (f i j = true ∧ R.any (f k) = true) ∨
          (f i k = true ∧ R.any (f j) = true) ∨
          (f j k = true ∧ R.any (f i) = true) ∨
          ((f i j = true ∨ f i k = true ∨ f j k = true) ∧
            (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧
        (f a d = true → f b c = true →
          (f i j = true ∧ R.any (f k) = true) ∨
          (f i k = true ∧ R.any (f j) = true) ∨
          (f j k = true ∧ R.any (f i) = true) ∨
          ((f i j = true ∨ f i k = true ∨ f j k = true) ∧
            (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true))))
      (pair :
        let R := [a, b, c, d]
        let missing := fun x y => f x y && !(R.contains x && R.contains y)
        f u v = false ∧
          (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → missing x y = false) ∧
          (∀ x, x ≠ u → x ≠ v → missing x u = false ∨ missing x v = false))
      (matching : (f a b = false ∧ f c d = false) ∨
        (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false))
      (hn : [a, b, c, d, i, j, k].Nodup) (huv : u ≠ v) :
      C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    rcases pair with ⟨hu, hrest, hcross⟩
    exact RootPairMinor.root_pair_minor G t A B ht hAB hroots hconn hadj
      E [a, b, c, d] u v huv hf (hc a b c d i j k hn matching tests) hu hrest hcross
  rcases List.mem_cons.mp hE with he | htail
  · subst E
    rcases ClassPair3.class_pair_3_08 with ⟨⟨hm₁, hm₂, h₁, h₂, h₃⟩, hp⟩
    exact finish (a := 0) (b := 1) (c := 2) (d := 5)
      (i := 3) (j := 4) (k := 6) (u := 0) (v := 6)
      ⟨h₁, h₂, h₃⟩ hp (Or.inr (Or.inr ⟨hm₁, hm₂⟩)) (by decide) (by decide)
  · rcases List.mem_cons.mp htail with he | hlast
    · subst E
      first
      | rcases ClassPair3.class_pair_3_09 with ⟨⟨hm₁, hm₂, h₁, h₂, h₃⟩, hp⟩
        refine finish ⟨h₁, h₂, h₃⟩ hp ?_ (by decide) (by decide)
        first
        | exact Or.inl ⟨hm₁, hm₂⟩
        | exact Or.inr (Or.inl ⟨hm₁, hm₂⟩)
        | exact Or.inr (Or.inr ⟨hm₁, hm₂⟩)
      | refine finish (a := 1) (b := 2) (c := 5) (d := 6)
          (i := 0) (j := 3) (k := 4) (u := 0) (v := 3)
          ?_ ?_ (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
        · dsimp only [f]
          decide
        · refine ⟨rfl, ?_, ?_⟩
          · dsimp only [f]
            intro x y
            fin_cases x <;> fin_cases y <;> decide
          · dsimp only [f]
            intro x
            fin_cases x <;> decide
    · have he := List.mem_singleton.mp hlast
      subst E
      first
      | rcases ClassPair3.class_pair_3_10 with ⟨⟨hm₁, hm₂, h₁, h₂, h₃⟩, hp⟩
        refine finish ⟨h₁, h₂, h₃⟩ hp ?_ (by decide) (by decide)
        first
        | exact Or.inl ⟨hm₁, hm₂⟩
        | exact Or.inr (Or.inl ⟨hm₁, hm₂⟩)
        | exact Or.inr (Or.inr ⟨hm₁, hm₂⟩)
      | refine finish (a := 1) (b := 2) (c := 3) (d := 6)
          (i := 0) (j := 4) (k := 5) (u := 0) (v := 5)
          ?_ ?_ (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by decide) (by decide)
        · dsimp only [f]
          decide
        · refine ⟨rfl, ?_, ?_⟩
          · dsimp only [f]
            intro x y
            fin_cases x <;> fin_cases y <;> decide
          · dsimp only [f]
            intro x
            fin_cases x <;> decide

end PaperFour.FinishPair3

#print axioms PaperFour.FinishPair3.finish_pair_3
