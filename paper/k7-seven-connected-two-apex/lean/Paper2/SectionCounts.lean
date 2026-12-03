module

public import Paper2.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Paper2

/-- The endpoint-allowing cut in Theorem 5.7 exhausts the three section
vertices and all four stationary contacts. -/
theorem saturated_section_cut {V : Type} [Finite V] {N Z S : Set V}
    (hN : 7 ≤ N.ncard) (hle : N ⊆ Z ∪ S) (hdisj : Disjoint Z S)
    (hZ : Z.ncard ≤ 3) (hS : S.ncard ≤ 4) :
    N = Z ∪ S ∧ Z.ncard = 3 ∧ S.ncard = 4 := by
  have hcard := Set.ncard_le_ncard hle
  rw [Set.ncard_union_eq hdisj] at hcard
  have he : (Z ∪ S).ncard ≤ N.ncard := by
    rw [Set.ncard_union_eq hdisj]
    omega
  exact ⟨Set.eq_of_subset_of_ncard_le hle he, by omega, by omega⟩

/-- The numerical contradiction for the three planar pages of an isolated
four-rail claw. Each page uses the same spine, so the total edge count
subtracts the two extra copies of its edges. The degree inequalities allow
all eight rail endpoints, including the two spine endpoints. -/
theorem isolated_claw_leaf_order {s e : ℕ} {n t pages cross : Fin 3 → ℕ}
    (hs : 1 ≤ s)
    (pageBound : ∀ i, pages i + t i + 3 ≤ 2 * s + 3 * n i)
    (edges : e + 2 * (s - 1) = ∑ i, pages i)
    (totalDegree : 7 * (s + ∑ i, n i) ≤ 2 * e + 56)
    (crossBound : ∀ i, cross i + 2 ≤ s + 2 * n i)
    (spineDegree : 7 * s ≤ 2 * (s - 1) + (∑ i, cross i) + 14) :
    (∑ i, t i) ≤ 22 := by
  have hpage₀ := pageBound 0
  have hpage₁ := pageBound 1
  have hpage₂ := pageBound 2
  have hcross₀ := crossBound 0
  have hcross₁ := crossBound 1
  have hcross₂ := crossBound 2
  simp only [Fin.sum_univ_three] at edges totalDegree spineDegree ⊢
  omega

end Paper2
