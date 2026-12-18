import PaperFour.ChordCut

namespace PaperFour.InducedOdd
open C21 C21.Graph Finset
open scoped Classical
theorem induced_odd : ∀ (V : Type) (F : SimpleGraph V) (n : ℕ) (z : ℕ → V), Odd n → z n = z 0 → (∀ i, i < n → F.Adj (z i) (z (i+1))) → (∀ m : ℕ, ∀ w : ℕ → V, Odd m → w m = w 0 → (∀ i, i < m → F.Adj (w i) (w (i+1))) → n ≤ m) → ∀ i j : ℕ, i < j → j < n → (F.Adj (z i) (z j) ↔ i+1 = j ∨ (i = 0 ∧ j+1 = n)) := by
  intro V F n z hn hclose hwalk hmin i j hij hjn
  constructor
  · intro hadj
    by_cases hnext : i + 1 = j
    · exact Or.inl hnext
    by_cases hwrap : i = 0 ∧ j + 1 = n
    · exact Or.inr hwrap
    have hgap : i + 1 < j := by omega
    obtain ⟨m, w, hm, hwclose, hwwalk, hmn⟩ :=
      PaperFour.ChordCut.chord_cut V F n z hn hclose hwalk
        i j hij hjn hgap hwrap hadj
    exact (Nat.not_lt_of_ge (hmin m w hm hwclose hwwalk) hmn).elim
  · rintro (hnext | ⟨hi, hj⟩)
    · rw [← hnext]
      exact hwalk i (Nat.lt_trans hij hjn)
    · have he := hwalk j hjn
      rw [hj, hclose] at he
      rw [hi]
      exact he.symm

end PaperFour.InducedOdd

#print axioms PaperFour.InducedOdd.induced_odd
