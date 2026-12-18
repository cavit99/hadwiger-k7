import PaperFour

namespace PaperFour.RimDegree
open C21 C21.Graph Finset
open scoped Classical
theorem rim_point (d : ℕ) (hd : 3 ≤ d) : 4 ≤ d + (if d = 3 then 1 else 0) := by
  rcases Nat.lt_or_eq_of_le hd with hlt | rfl
  · exact Nat.le_trans (Nat.succ_le_of_lt hlt) (Nat.le_add_right d (if d = 3 then 1 else 0))
  · decide
theorem rim_degree : ∀ (n : ℕ) (L : Finset (Fin n)) (d : Fin n → ℕ),
    (∀ x ∈ L, 3 ≤ d x) → 4*L.card ≤ (∑ x ∈ L, d x) + (L.filter (fun x => d x = 3)).card := by
  intro n L d hd
  have hpt : ∀ x ∈ L, 4 ≤ d x + (if d x = 3 then 1 else 0) :=
    fun x hx => rim_point (d x) (hd x hx)
  calc
    4*L.card = ∑ x ∈ L, 4 := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ x ∈ L, (d x + (if d x = 3 then 1 else 0)) := Finset.sum_le_sum hpt
    _ = (∑ x ∈ L, d x) + ∑ x ∈ L, (if d x = 3 then 1 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ x ∈ L, d x) + (L.filter (fun x => d x = 3)).card := by
      rw [Finset.sum_boole, Nat.cast_id]

end PaperFour.RimDegree

#print axioms PaperFour.RimDegree.rim_degree
