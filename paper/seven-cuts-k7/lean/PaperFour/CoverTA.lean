import PaperFour

namespace PaperFour.CoverTA
open C21 C21.Graph Finset
open scoped Classical
theorem cover_ta : ∀ f : Fin 7 → Bool, ∃ c : Bool, (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([2,3,5,6] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([5] : List (Fin 7))) ∨ (∀ x ∈ (([2,3,5,6] : List (Fin 7))), f x = c ↔ x ∈ ([3,5] : List (Fin 7))) := by
  intro f
  have check (c : Bool) (L : List (Fin 7)) :
      (∀ x ∈ ([2, 3, 5, 6] : List (Fin 7)), f x = c ↔ x ∈ L) ↔
        (f 2 = c ↔ (2 : Fin 7) ∈ L) ∧
        (f 3 = c ↔ (3 : Fin 7) ∈ L) ∧
        (f 5 = c ↔ (5 : Fin 7) ∈ L) ∧
        (f 6 = c ↔ (6 : Fin 7) ∈ L) := by
    constructor
    · intro h
      exact ⟨h 2 (by simp), h 3 (by simp), h 5 (by simp), h 6 (by simp)⟩
    · rintro ⟨h₂, h₃, h₅, h₆⟩ x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h₂
      · exact h₃
      · exact h₅
      · exact h₆
  have h23 : (2 : Fin 7) ≠ 3 := by
    intro h
    have e : (2 : ℕ) = 3 := congrArg Fin.val h
    omega
  have h25 : (2 : Fin 7) ≠ 5 := by
    intro h
    have e : (2 : ℕ) = 5 := congrArg Fin.val h
    omega
  have h26 : (2 : Fin 7) ≠ 6 := by
    intro h
    have e : (2 : ℕ) = 6 := congrArg Fin.val h
    omega
  have h35 : (3 : Fin 7) ≠ 5 := by
    intro h
    have e : (3 : ℕ) = 5 := congrArg Fin.val h
    omega
  have h36 : (3 : Fin 7) ≠ 6 := by
    intro h
    have e : (3 : ℕ) = 6 := congrArg Fin.val h
    omega
  have h56 : (5 : Fin 7) ≠ 6 := by
    intro h
    have e : (5 : ℕ) = 6 := congrArg Fin.val h
    omega
  refine ⟨if f 3 = f 6 ∨ f 5 = f 6 then f 6 else !(f 6), ?_⟩
  simp only [check]
  generalize f 2 = b₂, f 3 = b₃, f 5 = b₅, f 6 = b₆
  cases b₂ <;> cases b₃ <;> cases b₅ <;> cases b₆ <;>
    simp [List.mem_cons, h23, h25, h26, h35, h36, h56,
      Ne.symm h23, Ne.symm h25, Ne.symm h26, Ne.symm h35, Ne.symm h36, Ne.symm h56]

end PaperFour.CoverTA

#print axioms PaperFour.CoverTA.cover_ta
