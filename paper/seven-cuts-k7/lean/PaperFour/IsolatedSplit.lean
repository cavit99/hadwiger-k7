import PaperFour.TriangleFreeFour

namespace PaperFour.IsolatedSplit
open C21 C21.Graph Finset
open scoped Classical
theorem contacts_other {G : Graph} {W P Q : Finset (Fin G.n)}
    (hunion : P ∪ Q = W) (hdisj : Disjoint P Q)
    (hQind : G.graph.IsIndepSet (↑Q : Set (Fin G.n)))
    (halpha : ∀ I ⊆ W, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hQ : Q.card = 2) {x : Fin G.n} (hx : x ∈ P) :
    ∃ y ∈ Q, G.graph.Adj x y := by
  by_contra hno
  push_neg at hno
  have hxQ : x ∉ Q := (Finset.disjoint_left.mp hdisj) hx
  have hI : G.graph.IsIndepSet (↑(insert x Q) : Set (Fin G.n)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with hax | haQ
    · rcases hb with hbx | hbQ
      · exact absurd (hax.trans hbx.symm) hab
      · rw [hax]
        exact hno b hbQ
    · rcases hb with hbx | hbQ
      · rw [hbx]
        intro h
        exact hno a haQ h.symm
      · exact hQind haQ hbQ hab
  have hsub : insert x Q ⊆ W := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzx | hzQ
    · rw [← hunion, hzx]
      exact Finset.mem_union_left Q hx
    · rw [← hunion]
      exact Finset.mem_union_right P hzQ
  have hle : (insert x Q).card ≤ 2 := halpha _ hsub hI
  rw [Finset.card_insert_of_notMem hxQ, hQ] at hle
  exact Nat.not_succ_le_self 2 hle
theorem isolated_split : ∀ (G : Graph) (W : Finset (Fin G.n)), W.card = 4 →
    (∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) →
    (∀ I ⊆ W, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) →
    ∃ P Q : Finset (Fin G.n), P ∪ Q = W ∧ Disjoint P Q ∧ P.card = 2 ∧ Q.card = 2 ∧
      G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ G.graph.IsIndepSet (↑Q : Set (Fin G.n)) ∧
      (∀ x ∈ P, ∃ y ∈ Q, G.graph.Adj x y) ∧ (∀ y ∈ Q, ∃ x ∈ P, G.graph.Adj x y) := by
  intro G W hW htri halpha
  obtain ⟨P, Q, hunion, hdisj, hPind, hQind⟩ := TriangleFreeFour.four_bipartite G W hW htri
  have hPW : P ⊆ W := by
    intro a ha
    rw [← hunion]
    exact Finset.mem_union_left Q ha
  have hQW : Q ⊆ W := by
    intro a ha
    rw [← hunion]
    exact Finset.mem_union_right P ha
  have hPcard : P.card ≤ 2 := halpha P hPW hPind
  have hQcard : Q.card ≤ 2 := halpha Q hQW hQind
  have hcards : P.card + Q.card = 4 := by
    rw [← hW, ← hunion]
    exact (Finset.card_union_of_disjoint hdisj).symm
  have hP2 : P.card = 2 := by
    apply le_antisymm hPcard
    apply Nat.le_of_add_le_add_right (b := 2)
    change 4 ≤ P.card + 2
    rw [← hcards]
    exact Nat.add_le_add_left hQcard P.card
  have hQ2 : Q.card = 2 := by
    apply le_antisymm hQcard
    apply Nat.le_of_add_le_add_left (a := 2)
    change 4 ≤ 2 + Q.card
    rw [← hcards]
    exact Nat.add_le_add_right hPcard Q.card
  refine ⟨P, Q, hunion, hdisj, hP2, hQ2, hPind, hQind, ?_, ?_⟩
  · intro x hx
    exact contacts_other hunion hdisj hQind halpha hQ2 hx
  · intro y hy
    have hunion' : Q ∪ P = W := by
      rw [Finset.union_comm]
      exact hunion
    obtain ⟨x, hx, hxy⟩ := contacts_other hunion' hdisj.symm hPind halpha hP2 hy
    exact ⟨x, hx, hxy.symm⟩

end PaperFour.IsolatedSplit

#print axioms PaperFour.IsolatedSplit.isolated_split
