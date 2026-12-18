import PaperFour.SumInside
import PaperFour.SumBoundary

namespace PaperFour.TotalCharge
open C21 C21.Graph Finset
open scoped Classical
theorem total_charge_five (t : ℕ) (h : 14 ≤ 5 * t) : 3 ≤ t := by
  omega

theorem total_charge_ineq
    (s5 s3 z k RI RL PI PL iCard lCard : ℕ)
    (hz : z ≤ s5)
    (hk : 6 ≤ k)
    (hEuler : 6 + PI + PL + k ≤ 6 * iCard + 4 * lCard + 8)
    (hRec : 5 * z ≤ RI + RL + k)
    (hI : 30 * iCard + RI ≤ 5 * PI + 5 * s5)
    (hL : 20 * lCard + RL ≤ 5 * PL + 5 * s3) :
    3 ≤ s5 - z + s3 := by
  have hSum : 30 * iCard + 20 * lCard + RI + RL ≤ 5 * PI + 5 * PL + 5 * s5 + 5 * s3 := by
    omega
  have hE0 : 5 * (6 + PI + PL + k) ≤ 5 * (6 * iCard + 4 * lCard + 8) := by
    omega
  have hLhs : 5 * (6 + PI + PL + k) = 30 + 5 * PI + 5 * PL + 5 * k := by
    omega
  have hRhs : 5 * (6 * iCard + 4 * lCard + 8) = 30 * iCard + 20 * lCard + 40 := by
    omega
  have hE : 30 + 5 * PI + 5 * PL + 5 * k ≤ 30 * iCard + 20 * lCard + 40 := by
    rw [← hLhs, ← hRhs]
    exact hE0
  have hComb : 30 + 5 * k + RI + RL ≤ 5 * s5 + 5 * s3 + 40 := by
    omega
  have hRec' : 5 * z + 4 * k ≤ RI + RL + 5 * k := by
    omega
  have hBound : 5 * z + 4 * k + 30 ≤ 5 * s5 + 5 * s3 + 40 := by
    omega
  have h24 : 24 ≤ 4 * k := by
    omega
  have h54 : 5 * z + 54 ≤ 5 * s5 + 5 * s3 + 40 := by
    omega
  have h14 : 5 * z + 14 ≤ 5 * s5 + 5 * s3 := by
    omega
  have hz5 : 5 * z ≤ 5 * s5 + 5 * s3 := by
    omega
  have h14' : 14 + 5 * z ≤ 5 * s5 + 5 * s3 := by
    omega
  have hsub : 14 ≤ 5 * s5 + 5 * s3 - 5 * z := (Nat.le_sub_iff_add_le hz5).mpr h14'
  have hsplit : s5 - z + s3 = s5 + s3 - z := by
    omega
  have hmul : 5 * (s5 + s3 - z) = 5 * (s5 + s3) - 5 * z := by
    omega
  have hdist : 5 * (s5 + s3) = 5 * s5 + 5 * s3 := by
    omega
  have hDiv : 14 ≤ 5 * (s5 - z + s3) := by
    rw [hsplit, hmul, hdist]
    exact hsub
  exact total_charge_five (s5 - z + s3) hDiv

theorem total_charge : ∀ (n : ℕ) (I L Z : Finset (Fin n)) (p d r : Fin n → ℕ) (k : ℕ),
    Z ⊆ I.filter (fun x => p x = 5) → 6 ≤ k →
    6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6*I.card + 4*L.card + 8 →
    5*Z.card ≤ (∑ x ∈ I, r x) + (∑ x ∈ L, r x) + k →
    (∀ x ∈ I, 5 ≤ p x) → (∀ x ∈ I, d x ≤ p x + 2) →
    (∀ x ∈ I, 0 < r x → 8 ≤ d x ∧ r x + 5 ≤ d x ∧ (d x = p x + 2 → 9 ≤ d x)) →
    (∀ x ∈ L, 3 ≤ p x) → (∀ x ∈ L, d x ≤ p x + 4) →
    (∀ x ∈ L, 0 < r x → 8 ≤ d x ∧ r x + 5 ≤ d x ∧ (d x = p x + 4 → 9 ≤ d x)) →
    3 ≤ ((I.filter (fun x => p x = 5)) \ Z).card + (L.filter (fun x => p x = 3)).card := by
  intro n I L Z p d r k hZ hk hEuler hRec hIp hId hIr hLp hLd hLr
  have hI : 30 * I.card + (∑ x ∈ I, r x) ≤
      5 * (∑ x ∈ I, p x) + 5 * (I.filter (fun x => p x = 5)).card :=
    SumInside.sum_inside n I p d r hIp hId hIr
  have hL : 20 * L.card + (∑ x ∈ L, r x) ≤
      5 * (∑ x ∈ L, p x) + 5 * (L.filter (fun x => p x = 3)).card :=
    SumBoundary.sum_boundary n L p d r hLp hLd hLr
  have hz : Z.card ≤ (I.filter (fun x => p x = 5)).card := card_le_card hZ
  rw [card_sdiff_of_subset hZ]
  exact total_charge_ineq
    (I.filter (fun x => p x = 5)).card
    (L.filter (fun x => p x = 3)).card
    Z.card k
    (∑ x ∈ I, r x) (∑ x ∈ L, r x)
    (∑ x ∈ I, p x) (∑ x ∈ L, p x)
    I.card L.card
    hz hk hEuler hRec hI hL

end PaperFour.TotalCharge

#print axioms PaperFour.TotalCharge.total_charge
