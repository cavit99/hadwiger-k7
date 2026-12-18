import PaperFour

namespace PaperFour.RootSupport
open C21 C21.Graph Finset
open scoped Classical
theorem root_support : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (R : Finset (Fin 7)) (X : Fin 7 → Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ i ∈ R, t i ∈ X i ∧ X i ⊆ A ∪ R.image t) → (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (X i) (X j)) → ∀ i ∈ R, X i ⊆ insert (t i) A := by
  classical
  intro G t A R X _ _ hX hdisj i hi v hv
  rcases Finset.mem_union.mp ((hX i hi).2 hv) with hvA | hvR
  · exact Finset.mem_insert.mpr (Or.inr hvA)
  · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hvR
    by_cases hij : i = j
    · exact Finset.mem_insert.mpr (Or.inl (heq.symm.trans (congrArg t hij.symm)))
    · have hvj : v ∈ X j := by
        rw [← heq]
        exact (hX j hj).1
      exact (Finset.disjoint_left.mp (hdisj i hi j hj hij) hv hvj).elim

end PaperFour.RootSupport

#print axioms PaperFour.RootSupport.root_support
