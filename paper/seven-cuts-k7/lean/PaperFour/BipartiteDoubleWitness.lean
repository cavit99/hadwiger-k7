import PaperFour

namespace PaperFour.BipartiteDoubleWitness
open C21 C21.Graph Finset
open scoped Classical
theorem bipartite_double_witness : ∀ (N : Fin 3 → Fin 4 → Prop) (a b c : Fin 3) (j k : Fin 4), [a,b,c].Nodup → j ≠ k → N a j → N b k → (∃ l : Fin 4, l ≠ j ∧ l ≠ k ∧ N c l) → (∀ l : Fin 4, ∃ r : Fin 3, N r l) → (∀ l l' : Fin 4, l ≠ l' → (∀ r : Fin 3, N r l ↔ r = c) → ¬ (∀ r : Fin 3, N r l' ↔ r = c)) → ∃ l l' : Fin 4, l ≠ j ∧ l ≠ k ∧ l' ≠ j ∧ l' ≠ k ∧ l ≠ l' ∧ N c l ∧ (N a l' ∨ N b l') := by
  intro N a b c j k hnodup _ _ _ hext hnon hdistinct
  have rows : ∀ x y z r : Fin 3, [x,y,z].Nodup → r = x ∨ r = y ∨ r = z := by
    decide
  have fresh : ∀ x y z : Fin 4, ∃ t : Fin 4, t ≠ x ∧ t ≠ y ∧ t ≠ z := by
    decide
  classical
  obtain ⟨l, hlj, hlk, hcl⟩ := hext
  obtain ⟨t, htj, htk, htl⟩ := fresh j k l
  have sole (u : Fin 4) (hu : ¬ (N a u ∨ N b u)) :
      ∀ r : Fin 3, N r u ↔ r = c := by
    have onlyC (r : Fin 3) (hr : N r u) : r = c := by
      rcases rows a b c r hnodup with hra | hrb | hrc
      · rw [hra] at hr
        exact (hu (Or.inl hr)).elim
      · rw [hrb] at hr
        exact (hu (Or.inr hr)).elim
      · exact hrc
    obtain ⟨s, hs⟩ := hnon u
    have hsc := onlyC s hs
    rw [hsc] at hs
    intro r
    refine ⟨onlyC r, ?_⟩
    intro hrc
    rw [hrc]
    exact hs
  by_cases ht : N a t ∨ N b t
  · exact ⟨l, t, hlj, hlk, htj, htk, htl.symm, hcl, ht⟩
  · have hsole := sole t ht
    have hct := (hsole c).2 rfl
    by_cases hl : N a l ∨ N b l
    · exact ⟨t, l, htj, htk, hlj, hlk, htl, hct, hl⟩
    · exact (hdistinct t l htl hsole (sole l hl)).elim

end PaperFour.BipartiteDoubleWitness

#print axioms PaperFour.BipartiteDoubleWitness.bipartite_double_witness
