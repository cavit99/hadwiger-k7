import PaperFour.ResidualGlue

namespace PaperFour.SpareRestore
open C21 C21.Graph Finset
open scoped Classical
theorem spare_restore : ∀ (G : Graph) (q : ℕ) (A B U W C R : Finset (Fin G.n)) (c g : Fin G.n → Fin q) (s : Fin q),
    SevenColour.CriticalAt q G → G.Separated A B → (∀ x, x ∈ U ∪ W ↔ x ∉ A ∧ x ∉ B) →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) → Disjoint U (C ∪ R) → W ⊆ C ∪ R →
    (∀ x ∈ U, c x = s) → (∀ x ∈ W, c x = g x) →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → g x = g y) →
    (∀ x ∈ (B ∪ (C ∪ R))ᶜ, ∀ y ∉ (B ∪ (C ∪ R))ᶜ, y ∉ B → G.graph.Adj x y →
      s ≠ c y ∧ (g x ∈ U.image g → g x ≠ c y)) → False := by
  intro G q A B U W C R c g s hcrit hsep hcov hc hg hUdisj hWsub hUs hWg hgeq hbdry
  apply PaperFour.ResidualGlue.residual_glue G q A B ((B ∪ (C ∪ R))ᶜ) U c g s hcrit hsep
  · rw [disjoint_left]
    intro z hz hzB
    exact mem_compl.mp hz (mem_union.mpr (Or.inl hzB))
  · exact hc
  · exact hg
  · intro z hz
    rw [mem_compl]
    intro hunion
    rcases mem_union.mp hunion with hzB | hzCR
    · exact ((hcov z).mp (mem_union.mpr (Or.inl hz))).2 hzB
    · exact disjoint_left.mp hUdisj hz hzCR
  · intro z hzA hzB hzRes
    have hznot : z ∉ B ∪ (C ∪ R) := mem_compl.mp hzRes
    rcases mem_union.mp ((hcov z).mpr ⟨hzA, hzB⟩) with hzU | hzW
    · exact ⟨hzU, hUs z hzU⟩
    · exact (hznot (mem_union.mpr (Or.inr (hWsub hzW)))).elim
  · intro z hzA hzB hzRes
    have hzIn : z ∈ B ∪ (C ∪ R) := by
      by_contra hnot
      exact hzRes (mem_compl.mpr hnot)
    have hzCR : z ∈ C ∪ R := by
      rcases mem_union.mp hzIn with hB | hCR
      · exact (hzB hB).elim
      · exact hCR
    rcases mem_union.mp ((hcov z).mpr ⟨hzA, hzB⟩) with hzU | hzW
    · exact (disjoint_left.mp hUdisj hzU hzCR).elim
    · exact hWg z hzW
  · intro z1 hz1 z2 hz2 hzadj
    have hz1not : z1 ∉ B ∪ (C ∪ R) := mem_compl.mp hz1
    have hz2not : z2 ∉ B ∪ (C ∪ R) := mem_compl.mp hz2
    have hz1B : z1 ∉ B := fun h => hz1not (mem_union.mpr (Or.inl h))
    have hz2B : z2 ∉ B := fun h => hz2not (mem_union.mpr (Or.inl h))
    have hz1C : z1 ∉ C := fun h => hz1not (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl h))))
    have hz2C : z2 ∉ C := fun h => hz2not (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl h))))
    have hz1R : z1 ∉ R := fun h => hz1not (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr h))))
    have hz2R : z2 ∉ R := fun h => hz2not (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr h))))
    exact hgeq z1 hz1B z2 hz2B hzadj (iff_of_false hz1C hz2C) (iff_of_false hz1R hz2R)
  · exact hbdry

end PaperFour.SpareRestore

#print axioms PaperFour.SpareRestore.spare_restore
