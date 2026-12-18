import PaperFour.ChargeBoundary

namespace PaperFour.SumBoundary
open C21 C21.Graph Finset
open scoped Classical
theorem sum_boundary : ∀ (n : ℕ) (X : Finset (Fin n)) (p d r : Fin n → ℕ),
    (∀ x ∈ X, 3 ≤ p x) → (∀ x ∈ X, d x ≤ p x + 4) →
    (∀ x ∈ X, 0 < r x → 8 ≤ d x ∧ r x + 5 ≤ d x ∧ (d x = p x + 4 → 9 ≤ d x)) →
    20*X.card + (∑ x ∈ X, r x) ≤ 5*(∑ x ∈ X, p x) + 5*(X.filter (fun x => p x = 3)).card := by
  intro n X p d r hp hd hr
  have hpoint : ∀ x ∈ X, 20 + r x ≤ 5 * p x + (if p x = 3 then 5 else 0) := by
    intro x hx
    exact ChargeBoundary.charge_boundary (p x) (d x) (r x) (hp x hx) (hd x hx) (hr x hx)
  have hscale : ∀ x ∈ X, (if p x = 3 then 5 else 0) = 5 * (if p x = 3 then 1 else 0) := by
    intro x _
    by_cases h : p x = 3
    · rw [if_pos h, if_pos h]
    · rw [ite_eq_right h, ite_eq_right h]
  calc
    20 * X.card + ∑ x ∈ X, r x
        = ∑ x ∈ X, 20 + ∑ x ∈ X, r x := by
          rw [sum_const, Nat.nsmul_eq_mul, mul_comm (X.card) 20]
      _ = ∑ x ∈ X, (20 + r x) := by
          rw [← sum_add_distrib]
      _ ≤ ∑ x ∈ X, (5 * p x + (if p x = 3 then 5 else 0)) :=
          sum_le_sum hpoint
      _ = ∑ x ∈ X, (5 * p x) + ∑ x ∈ X, (if p x = 3 then 5 else 0) := by
          rw [sum_add_distrib]
      _ = 5 * ∑ x ∈ X, p x + ∑ x ∈ X, (if p x = 3 then 5 else 0) := by
          rw [← mul_sum]
      _ = 5 * ∑ x ∈ X, p x + ∑ x ∈ X, 5 * (if p x = 3 then 1 else 0) := by
          rw [sum_congr rfl hscale]
      _ = 5 * ∑ x ∈ X, p x + 5 * ∑ x ∈ X, (if p x = 3 then 1 else 0) := by
          rw [← mul_sum]
      _ = 5 * ∑ x ∈ X, p x + 5 * (X.filter (fun x => p x = 3)).card := by
          rw [sum_boole, Nat.cast_id]

end PaperFour.SumBoundary

#print axioms PaperFour.SumBoundary.sum_boundary
