import PaperFour

namespace PaperFour.RootCutStrict
open C21 C21.Graph Finset
open scoped Classical
theorem root_cut_strict : ∀ (n : ℕ) (E D P Q : Finset (Fin n)), D.card = 3 → P ∪ Q = E ∪ D → D ⊆ P → 4 ≤ P.card → Q \ P ⊂ E := by
  classical
  intro n E D P Q hD hUnion hDP hP
  have hsub : Q \ P ⊆ E := by
    intro v hv
    obtain ⟨hvQ, hvP⟩ := Finset.mem_sdiff.mp hv
    have hvU : v ∈ P ∪ Q := Finset.mem_union.mpr (Or.inr hvQ)
    rw [hUnion] at hvU
    rcases Finset.mem_union.mp hvU with hvE | hvD
    · exact hvE
    · exact (hvP (hDP hvD)).elim
  have hPD : ¬ P ⊆ D := by
    intro h
    have hcard := Finset.card_le_card h
    omega
  have hw : ∃ v ∈ P, v ∉ D := by
    by_contra h
    apply hPD
    intro v hv
    by_contra hvD
    exact h ⟨v, hv, hvD⟩
  obtain ⟨v, hvP, hvD⟩ := hw
  have hvU : v ∈ P ∪ Q := Finset.mem_union.mpr (Or.inl hvP)
  rw [hUnion] at hvU
  have hvE : v ∈ E := (Finset.mem_union.mp hvU).resolve_right hvD
  have hnsub : ¬ E ⊆ Q \ P := by
    intro h
    exact (Finset.mem_sdiff.mp (h hvE)).2 hvP
  first
  | exact lt_of_le_not_le hsub hnsub
  | exact ⟨hsub, hnsub⟩
  | apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    apply hnsub
    intro x hx
    rw [heq]
    exact hx

end PaperFour.RootCutStrict

#print axioms PaperFour.RootCutStrict.root_cut_strict
