import PaperFour

namespace PaperFour.PairContacts
open C21 C21.Graph Finset
open scoped Classical
theorem pair_contacts : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X : Fin 7 → Finset (Fin G.n)), (∀ i, t i ∈ X i) → ∀ (E : List (Fin 7 × Fin 7)), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); ∀ (R : List (Fin 7)) (u v : Fin 7), u ≠ v → (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∀ i j, i ≠ j → i ∈ R → j ∈ R → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y)) → let missing := fun x y => f x y && !(R.contains x && R.contains y); f u v = false → (∀ x y : Fin 7, x ≠ u → x ≠ v → y ≠ u → y ≠ v → missing x y = false) → (∀ x : Fin 7, x ≠ u → x ≠ v → missing x u = false ∨ missing x v = false) → (∃ x ∈ X u, ∃ y ∈ X v, G.graph.Adj x y) ∧ (∀ i j, i ≠ j → i ≠ u → i ≠ v → j ≠ u → j ≠ v → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y)) ∧ (∀ i, i ≠ u → i ≠ v → (∃ x ∈ X i, ∃ y ∈ X u, G.graph.Adj x y) ∨ (∃ x ∈ X i, ∃ y ∈ X v, G.graph.Adj x y)) := by
  classical
  intro G t X ht E f R u v huv hgraph hR missing hfuv hclique hdom
  have contact_of_false (i j : Fin 7) (hij : i ≠ j) (hf : f i j = false) :
      ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y := by
    have hadj : G.graph.Adj (t i) (t j) := by
      by_contra hn
      have htrue : f i j = true := (hgraph i j hij).2 hn
      rw [hf] at htrue
      cases htrue
    exact ⟨t i, ht i, t j, ht j, hadj⟩
  have mem_of_contains (i : Fin 7) (hi : R.contains i = true) : i ∈ R := by
    first
    | simpa only [List.contains_iff_mem] using hi
    | simpa using hi
  have contact_of_missing_false (i j : Fin 7) (hij : i ≠ j)
      (hm : missing i j = false) :
      ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y := by
    cases hf : f i j with
    | false => exact contact_of_false i j hij hf
    | true =>
        change (f i j && !(R.contains i && R.contains j)) = false at hm
        cases hi : R.contains i <;> cases hj : R.contains j
        · simp only [hf, hi, hj] at hm <;> cases hm
        · simp only [hf, hi, hj] at hm <;> cases hm
        · simp only [hf, hi, hj] at hm <;> cases hm
        · exact hR i j hij (mem_of_contains i hi) (mem_of_contains j hj)
  refine ⟨contact_of_false u v huv hfuv, ?_, ?_⟩
  · intro i j hij hiu hiv hju hjv
    exact contact_of_missing_false i j hij (hclique i j hiu hiv hju hjv)
  · intro i hiu hiv
    rcases hdom i hiu hiv with h | h
    · exact Or.inl (contact_of_missing_false i u hiu h)
    · exact Or.inr (contact_of_missing_false i v hiv h)

end PaperFour.PairContacts

#print axioms PaperFour.PairContacts.pair_contacts
