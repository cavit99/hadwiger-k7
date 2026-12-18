import PaperFour.ChargeCount

namespace PaperFour.ChargeFlow
open C21 C21.Graph Finset
open scoped Classical
lemma per_sender_three (G : Graph) (I L C : Finset (Fin G.n)) (z : Fin G.n) :
    ((I ∪ L ∪ C) ∩ G.neighbours z).card ≤
      (I ∩ G.neighbours z).card + (L ∩ G.neighbours z).card + (C ∩ G.neighbours z).card := by
  rw [union_inter_distrib_right, union_inter_distrib_right]
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
theorem charge_flow : ∀ (G : Graph) (I L C Z : Finset (Fin G.n)) (k : ℕ),
    (∀ z ∈ Z, 5 ≤ ((I ∪ L ∪ C) ∩ G.neighbours z).card) →
    (∑ t ∈ C, (Z ∩ G.neighbours t).card) ≤ k →
    5*Z.card ≤ (∑ x ∈ I, (Z ∩ G.neighbours x).card) + (∑ x ∈ L, (Z ∩ G.neighbours x).card) + k := by
  intro G I L C Z k hZ hk
  have hpt : ∀ z ∈ Z, 5 ≤ (I ∩ G.neighbours z).card + (L ∩ G.neighbours z).card +
      (C ∩ G.neighbours z).card := by
    intro z hz
    exact (hZ z hz).trans (per_sender_three G I L C z)
  have hsum : 5 * Z.card ≤ ∑ z ∈ Z, ((I ∩ G.neighbours z).card + (L ∩ G.neighbours z).card +
      (C ∩ G.neighbours z).card) := by
    have hle : ∑ z ∈ Z, 5 ≤ ∑ z ∈ Z, ((I ∩ G.neighbours z).card + (L ∩ G.neighbours z).card +
        (C ∩ G.neighbours z).card) :=
      Finset.sum_le_sum hpt
    have heq : ∑ z ∈ Z, 5 = Z.card * 5 := by
      exact Finset.sum_const_nat fun _ _ => rfl
    rw [heq, Nat.mul_comm] at hle
    exact hle
  have hI := (_root_.PaperFour.ChargeCount.charge_count G I Z).symm
  have hL := (_root_.PaperFour.ChargeCount.charge_count G L Z).symm
  have hC := (_root_.PaperFour.ChargeCount.charge_count G C Z).symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hI, hL, hC] at hsum
  exact hsum.trans (Nat.add_le_add_left hk _)

end PaperFour.ChargeFlow

#print axioms PaperFour.ChargeFlow.charge_flow
