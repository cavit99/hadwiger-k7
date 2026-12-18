import PaperFour

namespace PaperFour.AttachmentMarks
open C21 C21.Graph Finset
open scoped Classical
theorem unmarked_spare : ∀ (I : Finset (Fin 6)) (M : Fin 6 → Fin 6 → Prop), I.card = 3 →
    (∀ i ∈ I, ∀ j ∈ I, M i j → M j i) →
    (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k → M i j → ¬ M i k) →
    ∃ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ M i j := by
  intro I M hcard hsym hinc
  obtain ⟨a, b, c, hab, hac, hbc, hI⟩ := Finset.card_eq_three.mp hcard
  have ha : a ∈ I := by rw [hI]; exact Finset.mem_insert_self _ _
  have hb : b ∈ I := by rw [hI]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc : c ∈ I := by
    rw [hI]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmem : ∀ j ∈ I, j = a ∨ j = b ∨ j = c := by
    intro j hj
    rw [hI] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact hj
  by_cases habM : M a b
  · refine ⟨c, hc, ?_⟩
    intro j hj hjc
    rcases hmem j hj with hja | hjb | hjc'
    · rw [hja]
      intro hM
      exact hinc a ha b hb c hc hab hac hbc habM (hsym c hc a ha hM)
    · rw [hjb]
      intro hM
      exact hinc b hb a ha c hc hab.symm hbc hac (hsym a ha b hb habM) (hsym c hc b hb hM)
    · exact (hjc hjc'.symm).elim
  · by_cases hacM : M a c
    · refine ⟨b, hb, ?_⟩
      intro j hj hjb
      rcases hmem j hj with hja | hjb' | hjc
      · rw [hja]
        intro hM
        exact habM (hsym b hb a ha hM)
      · exact (hjb hjb'.symm).elim
      · rw [hjc]
        intro hM
        exact hinc c hc a ha b hb hac.symm hbc.symm hab (hsym a ha c hc hacM) (hsym b hb c hc hM)
    · refine ⟨a, ha, ?_⟩
      intro j hj hja
      rcases hmem j hj with hja' | hjb | hjc
      · exact (hja hja'.symm).elim
      · rw [hjb]
        exact habM
      · rw [hjc]
        exact hacM

end PaperFour.AttachmentMarks

#print axioms PaperFour.AttachmentMarks.unmarked_spare
