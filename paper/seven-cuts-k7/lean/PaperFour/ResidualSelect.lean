import PaperFour

namespace PaperFour.ResidualSelect
open C21 C21.Graph Finset
open scoped Classical
theorem select_prescriptions : ∀ (G : Graph) (q : ℕ) (U R : Finset (Fin G.n)) (f : Fin G.n → Fin q) (s : Fin q), U ⊆ R →
    (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → f x = f y) →
    ∃ t : Fin G.n → Fin q, (∀ u ∈ U, t u = f u) ∧
      (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → t x = t y) ∧
      ∀ x ∈ R, t x = s ∨ (t x = f x ∧ f x ∈ U.image f) := by
  intro G q U R f s _ hconst
  refine ⟨fun x => if f x ∈ U.image f then f x else s, ?_, ?_, ?_⟩
  · intro u hu
    show (if f u ∈ U.image f then f u else s) = f u
    exact if_pos (Finset.mem_image_of_mem f hu)
  · intro x hx y hy hadj
    have hxy : f x = f y := hconst x hx y hy hadj
    show (if f x ∈ U.image f then f x else s) = (if f y ∈ U.image f then f y else s)
    rw [hxy]
  · intro x _
    by_cases h : f x ∈ U.image f
    · right
      refine ⟨?_, h⟩
      show (if f x ∈ U.image f then f x else s) = f x
      exact if_pos h
    · left
      show (if f x ∈ U.image f then f x else s) = s
      exact if_neg h

end PaperFour.ResidualSelect

#print axioms PaperFour.ResidualSelect.select_prescriptions
