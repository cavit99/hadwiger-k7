import PaperFour

namespace PaperFour.ChargeBalance
open C21 C21.Graph Finset
open scoped Classical
theorem charge_balance : ∀ (V : Type) (H : Finset V) (D : V → V → Prop), 
    (∑ x ∈ H, (H.filter (fun y => D x y)).card) =
    ∑ x ∈ H, (H.filter (fun y => D y x)).card := by
  intro V H D
  classical
  simp_rw [card_filter]
  rw [sum_comm]

end PaperFour.ChargeBalance

#print axioms PaperFour.ChargeBalance.charge_balance
