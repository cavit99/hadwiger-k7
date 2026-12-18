import PaperFour

namespace PaperFour.TripleDominate
open C21 C21.Graph Finset
open scoped Classical
theorem triple_dominates : ∀ (G : Graph) (T : Finset (Fin G.n)),
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    ∀ U ⊆ T, U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
    ∀ t ∈ T \ U, ∃ x ∈ U, G.graph.Adj t x := by
  intro G T hT U hUT hUcard hUindep t ht
  by_contra hdom
  have hno : ∀ x ∈ U, ¬ G.graph.Adj t x := by
    intro x hx hadj
    exact hdom ⟨x, hx, hadj⟩
  obtain ⟨htT, htU⟩ := Finset.mem_sdiff.mp ht
  have hIcard : (insert t U).card = 4 := by
    rw [Finset.card_insert_of_notMem htU, hUcard]
  have hIindep : G.graph.IsIndepSet (↑(insert t U) : Set (Fin G.n)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with haeq | ha
    · rcases hb with hbeq | hb
      · exact absurd (haeq.trans hbeq.symm) hab
      · rw [haeq]
        exact hno b hb
    · rcases hb with hbeq | hb
      · rw [hbeq]
        intro h
        exact hno a ha h.symm
      · exact hUindep (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
  have hIT : insert t U ⊆ T := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxeq | hx
    · rw [hxeq]
      exact htT
    · exact hUT hx
  have hle : (insert t U).card ≤ 3 := hT (insert t U) hIT hIindep
  rw [hIcard] at hle
  exact Nat.not_succ_le_self 3 hle

end PaperFour.TripleDominate

#print axioms PaperFour.TripleDominate.triple_dominates
