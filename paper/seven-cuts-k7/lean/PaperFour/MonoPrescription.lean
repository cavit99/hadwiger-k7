import PaperFour.SideContract

namespace PaperFour.MonoPrescription
open C21 C21.Graph Finset
open scoped Classical
theorem mono_prescription : ∀ (G : Graph) (q : ℕ) (A B C : Finset (Fin G.n)) (f : Fin G.n → Fin q) (s i : Fin q), SevenColour.CriticalAt q G →
    Disjoint C B → (G.graph.induce (↑C : Set (Fin G.n))).Connected →
    (∃ a ∈ C, ∃ b ∈ C, a ≠ b) → (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) →
    (∀ x ∉ A, x ∉ B → f x = if x ∈ C then i else s) →
    ∃ g : Fin G.n → Fin q, (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ C, ∀ y ∈ C, g x = g y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → x ∉ C → y ∉ C → g x = g y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → g x ≠ g y) := by
  intro G q A B C f s i hcrit hCB hconn htwo hproper hconst
  obtain ⟨g, hAdj, hC, hRes, hCut, _⟩ :=
    SideContract.side_prescription G q A B C (∅ : Finset (Fin G.n)) hcrit (by simp) hCB (by simp)
      hconn htwo (by
        intro x hxA hxB y hyA hyB hxy
        have hneq : (if x ∈ C then i else s) ≠ (if y ∈ C then i else s) := by
          rw [← hconst x hxA hxB, ← hconst y hyA hyB]
          exact hproper x hxB y hyB hxy
        have hxR : x ∉ (∅ : Finset (Fin G.n)) := by simp
        have hyR : y ∉ (∅ : Finset (Fin G.n)) := by simp
        rw [if_neg hxR, if_neg hyR]
        by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
        · exact absurd rfl (by
            rw [if_pos hx, if_pos hy] at hneq
            exact hneq)
        · rw [if_pos hx, if_neg hy]
          decide
        · rw [if_neg hx, if_pos hy]
          decide
        · exact absurd rfl (by
            rw [if_neg hx, if_neg hy] at hneq
            exact hneq))
  refine ⟨g, hAdj, hC, ?_, hCut⟩
  intro x hxB y hyB hxy hxN hyN
  exact hRes x hxB y hyB hxy (iff_of_false hxN hyN) (iff_of_false (by simp) (by simp))

end PaperFour.MonoPrescription

#print axioms PaperFour.MonoPrescription.mono_prescription
