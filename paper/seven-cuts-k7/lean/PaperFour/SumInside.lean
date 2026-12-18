import PaperFour.ChargeInside

namespace PaperFour.SumInside
open C21 C21.Graph Finset
open scoped Classical
theorem sum_inside : ∀ (n : ℕ) (X : Finset (Fin n)) (p d r : Fin n → ℕ),
    (∀ x ∈ X, 5 ≤ p x) → (∀ x ∈ X, d x ≤ p x + 2) →
    (∀ x ∈ X, 0 < r x → 8 ≤ d x ∧ r x + 5 ≤ d x ∧ (d x = p x + 2 → 9 ≤ d x)) →
    30*X.card + (∑ x ∈ X, r x) ≤ 5*(∑ x ∈ X, p x) + 5*(X.filter (fun x => p x = 5)).card := by
  intro n X p d r hp hd hr
  have hpt : ∀ x ∈ X, 30 + r x ≤ 5 * p x + if p x = 5 then 5 else 0 := by
    intro x hx
    exact PaperFour.ChargeInside.charge_inside (p x) (d x) (r x) (hp x hx) (hd x hx) (hr x hx)
  have hconst : ∑ x ∈ X, (30 : ℕ) = 30 * X.card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_id]
  have hmul : ∀ x ∈ X, (if p x = 5 then 5 else 0) = 5 * (if p x = 5 then 1 else 0) := by
    intro x _hx
    by_cases h : p x = 5
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  calc
    30 * X.card + ∑ x ∈ X, r x = ∑ x ∈ X, (30 + r x) := by
      rw [← hconst, ← Finset.sum_add_distrib]
    _ ≤ ∑ x ∈ X, (5 * p x + if p x = 5 then 5 else 0) := Finset.sum_le_sum hpt
    _ = ∑ x ∈ X, (5 * p x) + ∑ x ∈ X, (if p x = 5 then 5 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = 5 * ∑ x ∈ X, p x + ∑ x ∈ X, (if p x = 5 then 5 else 0) := by
      rw [← Finset.mul_sum]
    _ = 5 * ∑ x ∈ X, p x + 5 * ∑ x ∈ X, (if p x = 5 then 1 else 0) := by
      rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    _ = 5 * ∑ x ∈ X, p x + 5 * (X.filter (fun x => p x = 5)).card := by
      rw [Finset.sum_boole, Nat.cast_id]

end PaperFour.SumInside

#print axioms PaperFour.SumInside.sum_inside
