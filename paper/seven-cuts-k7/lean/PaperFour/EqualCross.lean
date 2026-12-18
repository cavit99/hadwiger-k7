import PaperFour

namespace PaperFour.EqualCross
open C21 C21.Graph Finset
open scoped Classical
theorem equal_cross : ∀ (G : Graph) (q : ℕ) (B U C R : Finset (Fin G.n)) (c g : Fin G.n → Fin q) (s i j h : Fin q),
    s ≠ i → s ≠ j → s ≠ h → (∀ x ∈ C, c x = i ∨ c x = h) →
    (∀ x ∈ R, c x = j ∨ c x = h) →
    (∀ x ∈ C, g x = h) → (∀ x ∈ R, g x = h) → i ∉ U.image g → j ∉ U.image g →
    (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → g x ≠ g y) →
    (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → g x ≠ g y) →
    ∀ x ∈ (B ∪ (C ∪ R))ᶜ, ∀ y ∉ (B ∪ (C ∪ R))ᶜ, y ∉ B → G.graph.Adj x y →
      s ≠ c y ∧ (g x ∈ U.image g → g x ≠ c y) := by
  intro G q B U C R c g s i j h hsi hsj hsh hC hR hgC hgR hi hj hcrossC hcrossR x hx y hy hyB hadj
  have hxOut : x ∉ B ∪ (C ∪ R) := (Finset.mem_compl).mp hx
  have hyIn : y ∈ B ∪ (C ∪ R) := by
    by_cases h : y ∈ B ∪ (C ∪ R)
    · exact h
    · exact False.elim (hy ((Finset.mem_compl).mpr h))
  have hxC : x ∉ C := by
    intro hxC
    exact hxOut (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hxC))))
  have hxR : x ∉ R := by
    intro hxR
    exact hxOut (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hxR))))
  have hyCR : y ∈ C ∪ R := (Finset.mem_union.mp hyIn).resolve_left hyB
  constructor
  · rcases Finset.mem_union.mp hyCR with hyC | hyR
    · rcases hC y hyC with hcy | hcy
      · rw [hcy]; exact hsi
      · rw [hcy]; exact hsh
    · rcases hR y hyR with hcy | hcy
      · rw [hcy]; exact hsj
      · rw [hcy]; exact hsh
  · intro hgxU
    rcases Finset.mem_union.mp hyCR with hyC | hyR
    · rcases hC y hyC with hcy | hcy
      · rw [hcy]
        intro hgx
        rw [hgx] at hgxU
        exact hi hgxU
      · rw [hcy]
        have hne := hcrossC y hyC x hxC hadj.symm
        rw [hgC y hyC] at hne
        exact hne.symm
    · rcases hR y hyR with hcy | hcy
      · rw [hcy]
        intro hgx
        rw [hgx] at hgxU
        exact hj hgxU
      · rw [hcy]
        have hne := hcrossR y hyR x hxR hadj.symm
        rw [hgR y hyR] at hne
        exact hne.symm

end PaperFour.EqualCross

#print axioms PaperFour.EqualCross.equal_cross
