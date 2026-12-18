import PaperFour.RootSupport

namespace PaperFour.RootSingletons
open C21 C21.Graph Finset
open scoped Classical
theorem root_singletons : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (R : Finset (Fin 7)) (X : Fin 7 → Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ i ∈ R, t i ∈ X i ∧ X i ⊆ A ∪ R.image t) → (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (X i) (X j)) → let Z := fun i => if i ∈ R then X i else {t i}; (∀ i, t i ∈ Z i ∧ Z i ⊆ insert (t i) A) ∧ (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) := by
  intro G t A R X ht hA hX hD
  have hs := PaperFour.RootSupport.root_support G t A R X ht hA hX hD
  have hnot : ∀ i ∈ R, ∀ j, i ≠ j → t j ∉ X i := by
    intro i hi j hij hmem
    rcases Finset.mem_insert.mp (hs i hi hmem) with heq | hmemA
    · exact hij (ht heq).symm
    · exact hA j hmemA
  dsimp only
  constructor
  · intro i
    by_cases hi : i ∈ R
    · rw [if_pos hi]
      exact ⟨(hX i hi).1, hs i hi⟩
    · rw [if_neg hi]
      refine ⟨by simp, ?_⟩
      intro v hv
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hv))
  · intro i j hij
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · simpa only [if_pos hi, if_pos hj] using hD i hi j hj hij
    · simp only [if_pos hi, if_neg hj]
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      have heq : v = t j := Finset.mem_singleton.mp hvj
      rw [heq] at hvi
      exact hnot i hi j hij hvi
    · simp only [if_neg hi, if_pos hj]
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      have heq : v = t i := Finset.mem_singleton.mp hvi
      rw [heq] at hvj
      exact hnot j hj i (Ne.symm hij) hvj
    · simp only [if_neg hi, if_neg hj]
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      have hei : v = t i := Finset.mem_singleton.mp hvi
      have hej : v = t j := Finset.mem_singleton.mp hvj
      exact hij (ht (hei.symm.trans hej))

end PaperFour.RootSingletons

#print axioms PaperFour.RootSingletons.root_singletons
