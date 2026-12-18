import PaperFour

namespace PaperFour.ChargeBoundary
open C21 C21.Graph Finset
open scoped Classical
theorem charge_boundary : ∀ (p d r : ℕ), 3 ≤ p → d ≤ p + 4 →
    (0 < r → 8 ≤ d ∧ r + 5 ≤ d ∧ (d = p + 4 → 9 ≤ d)) →
    20 + r ≤ 5*p + (if p = 3 then 5 else 0) := by
  intro p d r hp hd hcond
  have h3 : p = 3 → 20 + r ≤ 5 * p + 5 := by
    intro hp3
    subst hp3
    by_cases hr0 : r = 0
    · subst hr0
      omega
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      have hd8 : 8 ≤ d := (hcond hr).1
      omega
  have hnot : p ≠ 3 → 20 + r ≤ 5 * p := by
    intro hp3
    by_cases hr0 : r = 0
    · subst hr0
      have hp4 : 4 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp (Ne.symm hp3))
      omega
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      have hrd : r + 5 ≤ d := (hcond hr).2.1
      have hthr : d = p + 4 → 9 ≤ d := (hcond hr).2.2
      by_cases hdeq : d = p + 4
      · subst hdeq
        have h9 : 9 ≤ p + 4 := hthr rfl
        omega
      · have hd8 : 8 ≤ d := (hcond hr).1
        have hlt : d < p + 4 := Nat.lt_of_le_of_ne hd hdeq
        omega
  split
  next hp3 => first | exact h3 hp3 | exact hnot hp3
  next hp3 => first | exact h3 hp3 | exact hnot hp3

end PaperFour.ChargeBoundary

#print axioms PaperFour.ChargeBoundary.charge_boundary
