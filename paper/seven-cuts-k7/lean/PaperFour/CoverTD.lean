import PaperFour

namespace PaperFour.CoverTD
open C21 C21.Graph Finset
open scoped Classical
theorem cover_td : ∀ f : Fin 7 → Bool, ∃ c : Bool, (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,6] : List (Fin 7))) := by
  intro f
  have hW (c : Bool) (L : List (Fin 7)) :
      (∀ x ∈ ([2,3,5,6] : List (Fin 7)), f x = c ↔ x ∈ L) ↔
        (f 2 = c ↔ 2 ∈ L) ∧ (f 3 = c ↔ 3 ∈ L) ∧
          (f 5 = c ↔ 5 ∈ L) ∧ (f 6 = c ↔ 6 ∈ L) := by
    constructor
    · intro h
      exact ⟨h 2 (by simp), h 3 (by simp), h 5 (by simp), h 6 (by simp)⟩
    · rintro ⟨h2, h3, h5, h6⟩ x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h2
      · exact h3
      · exact h5
      · exact h6
  have h23 : (2 : Fin 7) ≠ 3 := by decide
  have h25 : (2 : Fin 7) ≠ 5 := by decide
  have h26 : (2 : Fin 7) ≠ 6 := by decide
  have h35 : (3 : Fin 7) ≠ 5 := by decide
  have h36 : (3 : Fin 7) ≠ 6 := by decide
  have h56 : (5 : Fin 7) ≠ 6 := by decide
  have classify (b2 b3 b5 b6 : Bool) : ∃ c : Bool,
      (b2 = c ∧ b3 = c ∧ b5 ≠ c ∧ b6 ≠ c) ∨
      (b2 ≠ c ∧ b3 = c ∧ b5 ≠ c ∧ b6 = c) ∨
      (b2 = c ∧ b3 = c ∧ b5 = c ∧ b6 ≠ c) ∨
      (b2 ≠ c ∧ b3 = c ∧ b5 = c ∧ b6 = c) ∨
      (b2 = c ∧ b3 = c ∧ b5 ≠ c ∧ b6 = c) ∨
      (b2 = c ∧ b3 ≠ c ∧ b5 = c ∧ b6 = c) ∨
      (b2 = c ∧ b3 = c ∧ b5 = c ∧ b6 = c) ∨
      (b2 = c ∧ b3 ≠ c ∧ b5 ≠ c ∧ b6 = c) ∨
      (b2 = c ∧ b3 = c ∧ b5 ≠ c ∧ b6 = c) := by
    cases b2 <;> cases b3 <;> cases b5 <;> cases b6
    all_goals
      first
      | refine ⟨false, ?_⟩
        decide
      | refine ⟨true, ?_⟩
        decide
  obtain ⟨c, hc⟩ := classify (f 2) (f 3) (f 5) (f 6)
  refine ⟨c, ?_⟩
  simp only [hW]
  simpa only [List.mem_cons, List.not_mem_nil, or_false, false_or,
    eq_self, true_or, or_true, iff_true, iff_false,
    h23, Ne.symm h23, h25, Ne.symm h25, h26, Ne.symm h26,
    h35, Ne.symm h35, h36, Ne.symm h36, h56, Ne.symm h56] using hc

end PaperFour.CoverTD

#print axioms PaperFour.CoverTD.cover_td
