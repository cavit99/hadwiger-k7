import PaperFour

namespace PaperFour.CoverTB
open C21 C21.Graph Finset
open scoped Classical
theorem cover_tb : ∀ f : Fin 7 → Bool, ∃ c : Bool, (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,3] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,3] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,3,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,3,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,3,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([1,5] : List (Fin 7))) ∨ (∀ x ∈ (([0,1,3,5] : List (Fin 7))), f x = c ↔ x ∈ ([0,1,5] : List (Fin 7))) := by
  intro f
  have atFour (c : Bool) (L : List (Fin 7)) :
      (∀ x ∈ ([0,1,3,5] : List (Fin 7)), f x = c ↔ x ∈ L) ↔
        (f 0 = c ↔ 0 ∈ L) ∧ (f 1 = c ↔ 1 ∈ L) ∧
        (f 3 = c ↔ 3 ∈ L) ∧ (f 5 = c ↔ 5 ∈ L) := by
    constructor
    · intro h
      exact ⟨h 0 (by simp), h 1 (by simp), h 3 (by simp), h 5 (by simp)⟩
    · rintro ⟨h0, h1, h3, h5⟩ x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h
      · simpa only [h] using h0
      · simpa only [h] using h1
      · simpa only [h] using h3
      · simpa only [h] using h5
  have neOfValNe {a b : Fin 7} (h : a.val ≠ b.val) : a ≠ b :=
    fun e => h (congrArg Fin.val e)
  have h01 : (0 : Fin 7) ≠ 1 := neOfValNe (by change (0 : ℕ) ≠ 1; intro h; cases h)
  have h03 : (0 : Fin 7) ≠ 3 := neOfValNe (by change (0 : ℕ) ≠ 3; intro h; cases h)
  have h05 : (0 : Fin 7) ≠ 5 := neOfValNe (by change (0 : ℕ) ≠ 5; intro h; cases h)
  have h13 : (1 : Fin 7) ≠ 3 := neOfValNe (by change (1 : ℕ) ≠ 3; intro h; cases h)
  have h15 : (1 : Fin 7) ≠ 5 := neOfValNe (by change (1 : ℕ) ≠ 5; intro h; cases h)
  have h35 : (3 : Fin 7) ≠ 5 := neOfValNe (by change (3 : ℕ) ≠ 5; intro h; cases h)
  simp only [atFour]
  simp only [List.mem_cons, List.not_mem_nil, h01, h03, h05, h13, h15, h35,
    Ne.symm h01, Ne.symm h03, Ne.symm h05, Ne.symm h13, Ne.symm h15, Ne.symm h35]
  generalize f 0 = b0
  generalize f 1 = b1
  generalize f 3 = b3
  generalize f 5 = b5
  cases b0 <;> cases b1 <;> cases b3 <;> cases b5 <;>
    first
    | refine ⟨false, ?_⟩
      simp <;> done
    | refine ⟨true, ?_⟩
      simp <;> done

end PaperFour.CoverTB

#print axioms PaperFour.CoverTB.cover_tb
