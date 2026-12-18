import PaperFour

namespace PaperFour.CommonWitness
open C21 C21.Graph Finset
open scoped Classical
theorem witness_misses_self {V : Type} {F : Finset (Finset V)} {T : Finset V}
    (hcov : ∀ x ∈ T, ∃ A ∈ F, x ∉ A)
    (hpriv : ∀ A ∈ F, ∃ x ∈ T, ∀ B ∈ F, B ≠ A → x ∈ B)
    {A : Finset V} (hA : A ∈ F) :
    ∃ x ∈ T, x ∉ A ∧ ∀ B ∈ F, B ≠ A → x ∈ B := by
  obtain ⟨x, hxT, hx⟩ := hpriv A hA
  obtain ⟨C, hC, hxn⟩ := hcov x hxT
  have hCA : C = A :=
    Classical.byContradiction fun hne => hxn (hx C hC hne)
  subst hCA
  exact ⟨x, hxT, hxn, hx⟩

theorem empty_intersection_witness : ∀ (V : Type) (F : Finset (Finset V)) (T : Finset V),
    (∀ x ∈ T, ∃ A ∈ F, x ∉ A) →
    (∀ A ∈ F, ∃ x ∈ T, ∀ B ∈ F, B ≠ A → x ∈ B) →
    ∃ f : ↥F → ↥T, Function.Injective f ∧ ∀ A B : ↥F, (f A).val ∈ B.val ↔ A ≠ B := by
  intro V F T hcov hpriv
  have hpick : ∀ A : ↥F, ∃ x : ↥T, x.val ∉ A.val ∧ ∀ B ∈ F, B ≠ A.val → x.val ∈ B := by
    intro A
    obtain ⟨x, hxT, hnot, hall⟩ := witness_misses_self hcov hpriv A.property
    exact ⟨⟨x, hxT⟩, hnot, hall⟩
  let f : ↥F → ↥T := fun A => Classical.choose (hpick A)
  have hf : ∀ A : ↥F, (f A).val ∉ A.val ∧ ∀ B ∈ F, B ≠ A.val → (f A).val ∈ B := by
    intro A
    exact Classical.choose_spec (hpick A)
  refine ⟨f, ?_, ?_⟩
  · intro A B hEq
    rcases Classical.em (A = B) with hAB | hne
    · exact hAB
    · have hmem : (f A).val ∈ B.val :=
        (hf A).2 B.val B.property (by
          intro hval
          exact hne (Subtype.ext hval.symm))
      rw [hEq] at hmem
      exact absurd hmem (hf B).1
  · intro A B
    constructor
    · intro hmem hAB
      have hown : (f A).val ∈ A.val := by
        rw [← congrArg Subtype.val hAB] at hmem
        exact hmem
      exact (hf A).1 hown
    · intro hne
      exact (hf A).2 B.val B.property (by
        intro hval
        exact hne (Subtype.ext hval.symm))

end PaperFour.CommonWitness

#print axioms PaperFour.CommonWitness.empty_intersection_witness
