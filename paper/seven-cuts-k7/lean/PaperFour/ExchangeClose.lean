import PaperFour.NoExposed
import PaperFour.TwoCharges

namespace PaperFour.ExchangeClose
open C21 C21.Graph Finset
open scoped Classical
theorem exchange_close : ∀ (V : Type) (H : Finset V) (D : V → V → Prop), 
    (∀ x ∈ H, ∃ y ∈ H, D x y) →
    (∀ x ∈ H, ∀ y ∈ H, D x y → ∃ z ∈ H, z ≠ y ∧ D x z) →
    (∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x) →
    (∀ x ∈ H, (H.filter (fun y => D x y ∨ D y x)).card ≤ 3) → H = ∅ := by
  intro V H D h1 h2 h3 h4
  exact PaperFour.NoExposed.no_exposed V H D h3
    (PaperFour.TwoCharges.two_charges V H D h1 h2) h4

end PaperFour.ExchangeClose

#print axioms PaperFour.ExchangeClose.exchange_close
