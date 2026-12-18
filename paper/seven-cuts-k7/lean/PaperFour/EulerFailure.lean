import PaperFour.RimDegree

namespace PaperFour.EulerFailure
open C21 C21.Graph Finset
open scoped Classical
theorem euler_failure : ∀ (n : ℕ) (I L : Finset (Fin n)) (d : Fin n → ℕ) (k : ℕ),
    6 ≤ k → 6 + (∑ x ∈ I, d x) + (∑ x ∈ L, d x) + k ≤ 6*I.card + 4*L.card + 8 →
    (∀ x ∈ L, 3 ≤ d x) → (L.filter (fun x => d x = 3)).card ≤ 2 →
    (∀ x ∈ I, 6 ≤ d x) → False := by
  intro n I L d k hk hle hL h3 hI
  have hsumL := RimDegree.rim_degree n L d hL
  have hconst : ∑ x ∈ I, 6 = 6 * I.card := by
    simp [Nat.mul_comm]
  have hsumI : 6 * I.card ≤ ∑ x ∈ I, d x := by
    rw [← hconst]
    exact sum_le_sum fun x hx => hI x hx
  omega

end PaperFour.EulerFailure

#print axioms PaperFour.EulerFailure.euler_failure
