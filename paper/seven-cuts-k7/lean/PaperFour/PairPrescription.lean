import PaperFour.SideContract

namespace PaperFour.PairPrescription
open C21 C21.Graph Finset
open scoped Classical
theorem pair_prescription : ∀ (G : Graph) (q : ℕ) (A B C R : Finset (Fin G.n)), SevenColour.CriticalAt q G →
    Disjoint C R → Disjoint C B → Disjoint R B →
    (G.graph.induce (↑C : Set (Fin G.n))).Connected →
    (∃ a ∈ C, ∃ b ∈ C, a ≠ b) →
    ∀ (f : Fin G.n → Fin q) (i j s : Fin q), (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) →
    (∀ x ∉ A, x ∉ B → f x = if x ∈ C then i else if x ∈ R then j else s) →
    ∃ f : Fin G.n → Fin q, (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ C, ∀ y ∈ C, f x = f y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → f x = f y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → f x ≠ f y) := by
  intro G q A B C R hcrit hCR hCB hRB hconn hpair f i j s hproper hpre
  apply PaperFour.SideContract.side_prescription G q A B C R hcrit hCR hCB hRB hconn hpair
  intro x hxA hxB y hyA hyB hadj hlab
  apply hproper x hxB y hyB hadj
  rw [hpre x hxA hxB, hpre y hyA hyB]
  by_cases hxC : x ∈ C
  · by_cases hyC : y ∈ C
    · simp only [if_pos hxC, if_pos hyC]
    · by_cases hyR : y ∈ R
      · simp only [if_pos hxC, if_neg hyC, if_pos hyR] at hlab
        exact absurd hlab (by decide)
      · simp only [if_pos hxC, if_neg hyC, if_neg hyR] at hlab
        exact absurd hlab (by decide)
  · by_cases hxR : x ∈ R
    · by_cases hyC : y ∈ C
      · simp only [if_neg hxC, if_pos hxR, if_pos hyC] at hlab
        exact absurd hlab (by decide)
      · by_cases hyR : y ∈ R
        · simp only [if_neg hxC, if_pos hxR, if_neg hyC, if_pos hyR]
        · simp only [if_neg hxC, if_pos hxR, if_neg hyC, if_neg hyR] at hlab
          exact absurd hlab (by decide)
    · by_cases hyC : y ∈ C
      · simp only [if_neg hxC, if_neg hxR, if_pos hyC] at hlab
        exact absurd hlab (by decide)
      · by_cases hyR : y ∈ R
        · simp only [if_neg hxC, if_neg hxR, if_neg hyC, if_pos hyR] at hlab
          exact absurd hlab (by decide)
        · simp only [if_neg hxC, if_neg hxR, if_neg hyC, if_neg hyR]

end PaperFour.PairPrescription

#print axioms PaperFour.PairPrescription.pair_prescription
