import PaperFour.ExposureDegree
import PaperFour.ExchangeClose

namespace PaperFour.NoExposure
open C21 C21.Graph Finset
open scoped Classical
theorem no_exposure : ∀ (V : Type) (T : Finset (Finset V)) (H : Finset (Finset V)) (D : Finset V → Finset V → Prop), H ⊆ T → (∀ M ∈ T, M.card = 3) → (∀ q : Finset V, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) → (∀ x ∈ H, ∀ y ∈ H, D x y → x ≠ y ∧ (x ∩ y).card = 2) →  
    (∀ x ∈ H, ∃ y ∈ H, D x y) →
    (∀ x ∈ H, ∀ y ∈ H, D x y → ∃ z ∈ H, z ≠ y ∧ D x z) →
    (∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x) →
H = ∅ := by
  intro V T H D hHT hthree hpairs hinter hout hsecond hasymm
  exact PaperFour.ExchangeClose.exchange_close (Finset V) H D
    hout hsecond hasymm
    (PaperFour.ExposureDegree.exposure_degree V T H D hHT hthree hpairs hinter)

end PaperFour.NoExposure

#print axioms PaperFour.NoExposure.no_exposure
