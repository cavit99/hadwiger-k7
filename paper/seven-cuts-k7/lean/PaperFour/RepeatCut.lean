import PaperFour

namespace PaperFour.RepeatCut
open C21 C21.Graph Finset
open scoped Classical
theorem repeat_cut : ∀ (V : Type) (F : SimpleGraph V) (n : ℕ) (z : ℕ → V), Odd n → z n = z 0 → (∀ i, i < n → F.Adj (z i) (z (i+1))) → ∀ i j : ℕ, i < j → j < n → z i = z j → ∃ (m : ℕ) (w : ℕ → V), Odd m ∧ w m = w 0 ∧ (∀ i, i < m → F.Adj (w i) (w (i+1))) ∧ m < n := by
  intro V F n z hn hz hadj i j hij hj heq
  by_cases hd : Odd (j - i)
  · refine ⟨j - i, fun k => z (i + k), hd, ?_, ?_, by omega⟩
    · change z (i + (j - i)) = z (i + 0)
      rw [show i + (j - i) = j by omega, Nat.add_zero]
      exact heq.symm
    · intro k hk
      change F.Adj (z (i + k)) (z (i + (k + 1)))
      rw [← Nat.add_assoc i k 1]
      exact hadj (i + k) (by omega)
  · have hm : Odd (n - (j - i)) := by
      rw [Nat.odd_iff] at hn hd ⊢
      omega
    refine ⟨n - (j - i), fun k => if k < i then z k else z (k + (j - i)),
      hm, ?_, ?_, by omega⟩
    · change
        (if n - (j - i) < i then z (n - (j - i)) else z (n - (j - i) + (j - i))) =
          (if 0 < i then z 0 else z (0 + (j - i)))
      have hmi : ¬ n - (j - i) < i := by omega
      rw [if_neg hmi, show n - (j - i) + (j - i) = n by omega, hz]
      by_cases hi : 0 < i
      · rw [if_pos hi]
      · rw [if_neg hi, show 0 + (j - i) = j by omega]
        have hi0 : i = 0 := by omega
        simpa only [hi0] using heq
    · intro k hk
      change F.Adj (if k < i then z k else z (k + (j - i)))
        (if k + 1 < i then z (k + 1) else z (k + 1 + (j - i)))
      by_cases hki : k < i
      · rw [if_pos hki]
        by_cases hnext : k + 1 < i
        · rw [if_pos hnext]
          exact hadj k (by omega)
        · rw [if_neg hnext]
          have hseam : k + 1 = i := by omega
          rw [show k + 1 + (j - i) = j by omega, ← heq, ← hseam]
          exact hadj k (by omega)
      · have hnext : ¬ k + 1 < i := by omega
        rw [if_neg hki, if_neg hnext,
          show k + 1 + (j - i) = (k + (j - i)) + 1 by omega]
        exact hadj (k + (j - i)) (by omega)

end PaperFour.RepeatCut

#print axioms PaperFour.RepeatCut.repeat_cut
