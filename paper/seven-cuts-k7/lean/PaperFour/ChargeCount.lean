import PaperFour

namespace PaperFour.ChargeCount
open C21 C21.Graph Finset
open scoped Classical
theorem charge_count : ∀ (G : Graph) (X Z : Finset (Fin G.n)),
    (∑ x ∈ X, (Z ∩ G.neighbours x).card) = ∑ z ∈ Z, (X ∩ G.neighbours z).card := by
  intro G X Z
  have hmem : ∀ {a b : Fin G.n}, a ∈ G.neighbours b ↔ b ∈ G.neighbours a := by
    intro a b
    rw [G.mem_neighbours, G.mem_neighbours]
    constructor
    · intro h
      exact h.symm
    · intro h
      exact h.symm
  have key : ∀ (S T : Finset (Fin G.n)),
      (S ∩ T).card = ∑ a ∈ S, if a ∈ T then 1 else 0 := by
    intro S T
    rw [sum_boole]
    rfl
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  refine sum_congr rfl ?_
  intro x _
  have hiff : z ∈ G.neighbours x ↔ x ∈ G.neighbours z := hmem
  by_cases hz : z ∈ G.neighbours x
  · rw [if_pos hz, if_pos (hiff.mp hz)]
  · rw [ite_eq_right hz, ite_eq_right (fun hx => hz (hiff.mpr hx))]

end PaperFour.ChargeCount

#print axioms PaperFour.ChargeCount.charge_count
