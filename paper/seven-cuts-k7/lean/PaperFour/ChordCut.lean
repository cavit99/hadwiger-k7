import PaperFour

namespace PaperFour.ChordCut
open C21 C21.Graph Finset
open scoped Classical
theorem chord_cut : ∀ (V : Type) (F : SimpleGraph V) (n : ℕ) (z : ℕ → V), Odd n → z n = z 0 → (∀ i, i < n → F.Adj (z i) (z (i+1))) → ∀ i j : ℕ, i < j → j < n → i+1 < j → ¬ (i = 0 ∧ j+1 = n) → F.Adj (z i) (z j) → ∃ (m : ℕ) (w : ℕ → V), Odd m ∧ w m = w 0 ∧ (∀ i, i < m → F.Adj (w i) (w (i+1))) ∧ m < n := by
  intro V F n z hn hclose hedge i j hij hj hgap hwrap hchord
  have hpar : j - i = 2 * ((j - i) / 2) ∨
      j - i = 2 * ((j - i) / 2) + 1 := by omega
  rcases hpar with heven | hodd
  · refine ⟨j - i + 1, fun k => if k ≤ j - i then z (i + k) else z i,
      ?_, ?_, ?_, ?_⟩
    · exact ⟨(j - i) / 2, by omega⟩
    · change (if j - i + 1 ≤ j - i then z (i + (j - i + 1)) else z i) =
        (if 0 ≤ j - i then z (i + 0) else z i)
      rw [if_neg (show ¬ (j - i + 1 ≤ j - i) by omega),
        if_pos (Nat.zero_le (j - i)), Nat.add_zero]
    · intro k hk
      change F.Adj (if k ≤ j - i then z (i + k) else z i)
        (if k + 1 ≤ j - i then z (i + (k + 1)) else z i)
      by_cases hlt : k < j - i
      · rw [if_pos (show k ≤ j - i by omega),
          if_pos (show k + 1 ≤ j - i by omega),
          show i + (k + 1) = (i + k) + 1 by omega]
        exact hedge (i + k) (by omega)
      · rw [if_pos (show k ≤ j - i by omega),
          if_neg (show ¬ (k + 1 ≤ j - i) by omega),
          show i + k = j by omega]
        exact hchord.symm
    · by_cases hi : i = 0
      · have hj' : j + 1 ≠ n := fun h => hwrap ⟨hi, h⟩
        omega
      · omega
  · obtain ⟨a, ha⟩ := hn
    let d := j - i - 1
    have hd : d = j - i - 1 := rfl
    refine ⟨n - d, fun k => if k ≤ i then z k else z (k + d),
      ?_, ?_, ?_, ?_⟩
    · exact ⟨a - (j - i) / 2, by omega⟩
    · change (if n - d ≤ i then z (n - d) else z (n - d + d)) =
        (if 0 ≤ i then z 0 else z (0 + d))
      rw [if_neg (show ¬ (n - d ≤ i) by omega), if_pos (Nat.zero_le i),
        show n - d + d = n by omega]
      exact hclose
    · intro k hk
      change F.Adj (if k ≤ i then z k else z (k + d))
        (if k + 1 ≤ i then z (k + 1) else z (k + 1 + d))
      by_cases hlt : k < i
      · rw [if_pos (show k ≤ i by omega), if_pos (show k + 1 ≤ i by omega)]
        exact hedge k (by omega)
      · by_cases heq : k = i
        · rw [if_pos (show k ≤ i by omega), if_neg (show ¬ (k + 1 ≤ i) by omega),
            heq, show i + 1 + d = j by omega]
          exact hchord
        · rw [if_neg (show ¬ (k ≤ i) by omega),
            if_neg (show ¬ (k + 1 ≤ i) by omega),
            show k + 1 + d = (k + d) + 1 by omega]
          exact hedge (k + d) (by omega)
    · omega

end PaperFour.ChordCut

#print axioms PaperFour.ChordCut.chord_cut
