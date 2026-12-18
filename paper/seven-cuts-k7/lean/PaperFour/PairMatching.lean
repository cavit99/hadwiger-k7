import PaperFour

namespace PaperFour.PairMatching
open C21 C21.Graph Finset
open scoped Classical
theorem perfect_two_matching : ∀ (G : Graph) (P Q : Finset (Fin G.n)), P.card = 2 → Q.card = 2 →
    (∀ x ∈ P, ∃ y ∈ Q, G.graph.Adj x y) → (∀ y ∈ Q, ∃ x ∈ P, G.graph.Adj x y) →
    ∃ a b c d, P = {a,b} ∧ Q = {c,d} ∧ a ≠ b ∧ c ≠ d ∧ G.graph.Adj a c ∧ G.graph.Adj b d := by
  intro G P Q hP hQ hPQ hQP
  obtain ⟨a, b, hab, hPab⟩ := Finset.card_eq_two.mp hP
  obtain ⟨c, d, hcd, hQcd⟩ := Finset.card_eq_two.mp hQ
  have haP : a ∈ P := hPab.symm ▸ Finset.mem_insert_self a {b}
  have hbP : b ∈ P := hPab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hcQ : c ∈ Q := hQcd.symm ▸ Finset.mem_insert_self c {d}
  have hdQ : d ∈ Q := hQcd.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  by_cases hac : G.graph.Adj a c
  · by_cases hbd : G.graph.Adj b d
    · exact ⟨a, b, c, d, hPab, hQcd, hab, hcd, hac, hbd⟩
    · have hbc : G.graph.Adj b c := by
        obtain ⟨y, hyQ, hby⟩ := hPQ b hbP
        have hy : y = c ∨ y = d := by
          rw [hQcd] at hyQ
          rw [Finset.mem_insert, Finset.mem_singleton] at hyQ
          exact hyQ
        rcases hy with hyc | hyd
        · rw [hyc] at hby
          exact hby
        · rw [hyd] at hby
          exact absurd hby hbd
      have had : G.graph.Adj a d := by
        obtain ⟨x, hxP, hdx⟩ := hQP d hdQ
        have hx : x = a ∨ x = b := by
          rw [hPab] at hxP
          rw [Finset.mem_insert, Finset.mem_singleton] at hxP
          exact hxP
        rcases hx with hxa | hxb
        · rw [hxa] at hdx
          exact hdx
        · rw [hxb] at hdx
          exact absurd hdx hbd
      exact ⟨a, b, d, c, hPab, hQcd.trans (Finset.pair_comm c d), hab, hcd.symm, had, hbc⟩
  · have had : G.graph.Adj a d := by
      obtain ⟨y, hyQ, hay⟩ := hPQ a haP
      have hy : y = c ∨ y = d := by
        rw [hQcd] at hyQ
        rw [Finset.mem_insert, Finset.mem_singleton] at hyQ
        exact hyQ
      rcases hy with hyc | hyd
      · rw [hyc] at hay
        exact absurd hay hac
      · rw [hyd] at hay
        exact hay
    have hbc : G.graph.Adj b c := by
      obtain ⟨x, hxP, hcx⟩ := hQP c hcQ
      have hx : x = a ∨ x = b := by
        rw [hPab] at hxP
        rw [Finset.mem_insert, Finset.mem_singleton] at hxP
        exact hxP
      rcases hx with hxa | hxb
      · rw [hxa] at hcx
        exact absurd hcx hac
      · rw [hxb] at hcx
        exact hcx
    exact ⟨a, b, d, c, hPab, hQcd.trans (Finset.pair_comm c d), hab, hcd.symm, had, hbc⟩

end PaperFour.PairMatching

#print axioms PaperFour.PairMatching.perfect_two_matching
