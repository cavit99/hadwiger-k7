import PaperFour

namespace PaperFour.ChargeInside
open C21 C21.Graph Finset
open scoped Classical
theorem charge_inside : ∀ (p d r : ℕ), 5 ≤ p → d ≤ p + 2 →
    (0 < r → 8 ≤ d ∧ r + 5 ≤ d ∧ (d = p + 2 → 9 ≤ d)) →
    30 + r ≤ 5*p + (if p = 5 then 5 else 0) := by
  intro p d r hp hd hr
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [Nat.add_zero]
    rcases Nat.eq_or_lt_of_le hp with hp5 | hp6
    · subst hp5
      rw [if_pos rfl]
    · rw [ite_eq_right (Nat.ne_of_gt hp6), Nat.add_zero]
      omega
  · obtain ⟨hd8, hrd, hcap⟩ := hr hr0
    have hdp : r + 5 ≤ p + 2 := le_trans hrd hd
    have hp6 : 6 ≤ p := by
      have h8 : 8 ≤ p + 2 := le_trans hd8 hd
      omega
    have hp5lt : 5 < p := by omega
    rw [ite_eq_right (Nat.ne_of_gt hp5lt), Nat.add_zero]
    by_cases h7 : 7 ≤ p
    · omega
    · have hpEq : p = 6 := by
        have hlt : p < 7 := Nat.lt_of_not_le h7
        omega
      subst hpEq
      have hdEq : d = 8 := Nat.le_antisymm hd hd8
      have h9 : 9 ≤ d := hcap hdEq
      have h98 : 9 ≤ 8 := by
        rw [hdEq] at h9
        exact h9
      exfalso
      omega

end PaperFour.ChargeInside

#print axioms PaperFour.ChargeInside.charge_inside
