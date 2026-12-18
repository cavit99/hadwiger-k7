import PaperFour

namespace PaperFour.PentagonSets
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_sets : ∀ A : Finset (Fin 5), (∀ x ∈ A, ∀ y ∈ A, ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) → A ∈ [(∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),({2} : Finset (Fin 5)),({3} : Finset (Fin 5)),({4} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),({0,3} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),({2,4} : Finset (Fin 5))] := by
  intro A h
  have eqFive (B : Finset (Fin 5))
      (e0 : 0 ∈ A ↔ 0 ∈ B) (e1 : 1 ∈ A ↔ 1 ∈ B)
      (e2 : 2 ∈ A ↔ 2 ∈ B) (e3 : 3 ∈ A ↔ 3 ∈ B)
      (e4 : 4 ∈ A ↔ 4 ∈ B) : A = B := by
    apply Finset.ext
    intro x
    fin_cases x <;> (first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4)
  have h01 (ha : 0 ∈ A) (hb : 1 ∈ A) : False :=
    h 0 ha 1 hb (Or.inl (by decide))
  have h12 (ha : 1 ∈ A) (hb : 2 ∈ A) : False :=
    h 1 ha 2 hb (Or.inl (by decide))
  have h23 (ha : 2 ∈ A) (hb : 3 ∈ A) : False :=
    h 2 ha 3 hb (Or.inl (by decide))
  have h34 (ha : 3 ∈ A) (hb : 4 ∈ A) : False :=
    h 3 ha 4 hb (Or.inl (by decide))
  have h40 (ha : 4 ∈ A) (hb : 0 ∈ A) : False :=
    h 4 ha 0 hb (Or.inl (by decide))
  by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;> by_cases h2 : 2 ∈ A <;>
    by_cases h3 : 3 ∈ A <;> by_cases h4 : 4 ∈ A
  all_goals
    try
      first
      | exact (h01 h0 h1).elim
      | exact (h12 h1 h2).elim
      | exact (h23 h2 h3).elim
      | exact (h34 h3 h4).elim
      | exact (h40 h4 h0).elim
  · have e : A = {0, 2} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {0, 3} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {0} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {1, 3} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {1, 4} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {1} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {2, 4} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {2} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {3} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = {4} := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4] <;> decide
    simp [e]
  · have e : A = ∅ := by
      apply eqFive <;> simp [h0, h1, h2, h3, h4]
    simp [e]

end PaperFour.PentagonSets

#print axioms PaperFour.PentagonSets.pentagon_sets
