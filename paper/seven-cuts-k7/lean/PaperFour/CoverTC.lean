import PaperFour

namespace PaperFour.CoverTC
open C21 C21.Graph Finset
open scoped Classical
theorem cover_tc : ∀ f : Fin 7 → Bool, ∃ c : Bool, (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,4] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,4] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,4] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,4,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,4,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,4,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,4,5] : List (Fin 7))) := by
  intro f
  have h01 : (0 : Fin 7) ≠ 1 := by decide
  have h04 : (0 : Fin 7) ≠ 4 := by decide
  have h05 : (0 : Fin 7) ≠ 5 := by decide
  have h14 : (1 : Fin 7) ≠ 4 := by decide
  have h15 : (1 : Fin 7) ≠ 5 := by decide
  have h45 : (4 : Fin 7) ≠ 5 := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    h01, h01.symm, h04, h04.symm, h05, h05.symm,
    h14, h14.symm, h15, h15.symm, h45, h45.symm]
  generalize f 0 = b0
  generalize f 1 = b1
  generalize f 4 = b4
  generalize f 5 = b5
  cases b0 <;> cases b1 <;> cases b4 <;> cases b5
  all_goals
    first
    | refine ⟨false, ?_⟩
      simpa using True.intro
    | refine ⟨true, ?_⟩
      simpa using True.intro

end PaperFour.CoverTC

#print axioms PaperFour.CoverTC.cover_tc
