import PaperFour

namespace PaperFour.FourSplit
open C21 C21.Graph Finset
open scoped Classical
theorem split_or_pairs : ∀ (G : Graph) (W : Finset (Fin G.n)), W.card = 4 →
  ∃ P Q : Finset (Fin G.n), P ∪ Q = W ∧ Disjoint P Q ∧ P.Nonempty ∧
    (∀ x ∈ P, ∀ y ∈ P, ¬ G.graph.Adj x y) ∧
    ((∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.graph.Adj x y) ∨
    (P.card = 2 ∧ Q.card = 2 ∧ (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.graph.Adj x y) ∧
     ∃ x ∈ P, ∃ y ∈ Q, G.graph.Adj x y)) := by
  intro G W hcard
  by_cases hclique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.graph.Adj x y
  · have hpos : 0 < W.card := by
      rw [hcard]
      exact Nat.succ_pos 3
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    refine ⟨{v}, W \ {v}, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · rw [mem_singleton.mp hx]
          exact hv
        · exact (mem_sdiff.mp hx).1
      · intro hx
        by_cases hxv : x = v
        · exact mem_union.mpr (Or.inl (mem_singleton.mpr hxv))
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx, fun h => hxv (mem_singleton.mp h)⟩))
    · rw [disjoint_left]
      intro x hx hxW
      exact (mem_sdiff.mp hxW).2 hx
    · exact ⟨v, mem_singleton_self v⟩
    · intro x hx y hy
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
      exact G.graph.loopless.irrefl _
    · left
      intro x hx y hy hxy
      exact hclique x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy
  · have hex : ∃ a b, a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ ¬ G.graph.Adj a b := by
      by_contra h
      apply hclique
      intro x hx y hy hxy
      by_contra hna
      exact h ⟨x, y, hx, hy, hxy, hna⟩
    obtain ⟨a, b, ha, hb, hab, hnab⟩ := hex
    let P0 : Finset (Fin G.n) := {a, b}
    let Q0 : Finset (Fin G.n) := W \ P0
    have hPsub : P0 ⊆ W := by
      intro x hx
      rw [show P0 = insert a {b} from rfl, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hPcard : P0.card = 2 := by
      rw [show P0 = {a, b} from rfl]
      exact card_pair hab
    have hunionPQ : P0 ∪ Q0 = W := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · exact hPsub hx
        · exact (mem_sdiff.mp hx).1
      · intro hx
        by_cases hxP : x ∈ P0
        · exact mem_union.mpr (Or.inl hxP)
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx, hxP⟩))
    have hdisjPQ : Disjoint P0 Q0 := by
      rw [disjoint_left]
      intro x hxP hxQ
      exact (mem_sdiff.mp hxQ).2 hxP
    have hQcard : Q0.card = 2 := by
      have h := card_union_of_disjoint hdisjPQ
      rw [hunionPQ, hPcard, hcard] at h
      have h' : 2 + Q0.card = 4 := h.symm
      exact Nat.add_left_cancel (h'.trans (show (4 : ℕ) = 2 + 2 from rfl))
    have hPind : ∀ x ∈ P0, ∀ y ∈ P0, ¬ G.graph.Adj x y := by
      intro x hx y hy
      rw [show P0 = insert a {b} from rfl, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.graph.loopless.irrefl _
      · exact hnab
      · exact fun h => hnab h.symm
      · exact G.graph.loopless.irrefl _
    obtain ⟨c, d, _, hQeq⟩ := card_eq_two.mp hQcard
    by_cases hcdadj : G.graph.Adj c d
    · refine ⟨P0, Q0, hunionPQ, hdisjPQ, ?_, hPind, ?_⟩
      · refine ⟨a, ?_⟩
        rw [show P0 = insert a {b} from rfl]
        exact mem_insert_self a {b}
      · left
        intro x hx y hy hxy
        rw [hQeq, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hcdadj
        · exact hcdadj.symm
        · exact (hxy rfl).elim
    · have hQind : ∀ x ∈ Q0, ∀ y ∈ Q0, ¬ G.graph.Adj x y := by
        intro x hx y hy
        rw [hQeq, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact G.graph.loopless.irrefl _
        · exact hcdadj
        · exact fun h => hcdadj h.symm
        · exact G.graph.loopless.irrefl _
      by_cases hcross : ∃ x ∈ P0, ∃ y ∈ Q0, G.graph.Adj x y
      · refine ⟨P0, Q0, hunionPQ, hdisjPQ, ?_, hPind, ?_⟩
        · refine ⟨a, ?_⟩
          rw [show P0 = insert a {b} from rfl]
          exact mem_insert_self a {b}
        · right
          exact ⟨hPcard, hQcard, hQind, hcross⟩
      · have hnocross : ∀ x ∈ P0, ∀ y ∈ Q0, ¬ G.graph.Adj x y := by
          intro x hx y hy hxy
          exact hcross ⟨x, hx, y, hy, hxy⟩
        refine ⟨W, ∅, ?_, ?_, ?_, ?_, ?_⟩
        · exact union_empty W
        · rw [disjoint_left]
          intro x _ hx
          exact absurd hx (notMem_empty (a := x))
        · exact ⟨a, ha⟩
        · intro x hx y hy
          have hxsplit : x ∈ P0 ∨ x ∈ Q0 := by
            have hx' : x ∈ P0 ∪ Q0 := by
              rw [hunionPQ]
              exact hx
            exact mem_union.mp hx'
          have hysplit : y ∈ P0 ∨ y ∈ Q0 := by
            have hy' : y ∈ P0 ∪ Q0 := by
              rw [hunionPQ]
              exact hy
            exact mem_union.mp hy'
          rcases hxsplit with hxP | hxQ <;> rcases hysplit with hyP | hyQ
          · exact hPind x hxP y hyP
          · exact hnocross x hxP y hyQ
          · intro h
            exact hnocross y hyP x hxQ h.symm
          · exact hQind x hxQ y hyQ
        · left
          intro x hx
          exact absurd hx (notMem_empty (a := x))

end PaperFour.FourSplit

#print axioms PaperFour.FourSplit.split_or_pairs
