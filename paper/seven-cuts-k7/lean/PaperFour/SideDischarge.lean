import PaperFour.RimLoss
import PaperFour.InteriorLoss
import PaperFour.RecipientLimit
import PaperFour.InsideRecipient
import PaperFour.RimRecipient
import PaperFour.ChargeFlow
import PaperFour.TotalCharge

namespace PaperFour.SideDischarge
open C21 C21.Graph Finset
open scoped Classical
theorem side_discharge : ∀ (G : Graph) (I L C W F Z : Finset (Fin G.n)) (p : Fin G.n → ℕ) (k : ℕ), W.card = 4 → F ⊆ W → F.card = 2 → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → (∀ v ∈ I ∪ L, 7 ≤ G.deg v) → (∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) → 6 ≤ k → 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6*I.card + 4*L.card + 8 → Z ⊆ I.filter (fun x => p x = 5) → (∀ z ∈ Z, 5 ≤ ((I ∪ L ∪ C) ∩ G.neighbours z).card) → (∑ t ∈ C, (Z ∩ G.neighbours t).card) ≤ k → (∀ z ∈ Z, ∀ v ∈ I ∪ L, G.graph.Adj z v → 8 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) → (∀ v, ∀ S ⊆ G.neighbours v, G.graph.IsIndepSet (↑S : Set (Fin G.n)) → S.card + 5 ≤ G.deg v) → 3 ≤ ((I.filter (fun x => p x = 5)) \ Z).card + (L.filter (fun x => p x = 3)).card := by
  intro G I L C W F Z p k hW hFW hF hnonadj hmin hmax hk hEuler hZ
    hsend hC hadj hindep
  have hI :=
    PaperFour.InteriorLoss.interior_loss G I L W F p hW hFW hF hnonadj hmin hmax
  have hL :=
    PaperFour.RimLoss.rim_loss G I L W F p hW hFW hF hnonadj hmin hmax
  have hrec :=
    PaperFour.RecipientLimit.recipient_limit G I L W F Z p hZ hI hadj hindep
  have hrecI :=
    PaperFour.InsideRecipient.inside_recipient G I L W F Z p
      hW hFW hF hnonadj hmin hmax hrec
  have hrecL :=
    PaperFour.RimRecipient.rim_recipient G I L W F Z p
      hW hFW hF hnonadj hmin hmax hrec
  have hflow := PaperFour.ChargeFlow.charge_flow G I L C Z k hsend hC
  exact PaperFour.TotalCharge.total_charge G.n I L Z p G.deg
    (fun v => (Z ∩ G.neighbours v).card) k hZ hk hEuler hflow
    (fun v hv => (hI v hv).1) (fun v hv => (hI v hv).2.1) hrecI
    (fun v hv => (hL v hv).1) (fun v hv => (hL v hv).2.1) hrecL

end PaperFour.SideDischarge

#print axioms PaperFour.SideDischarge.side_discharge
