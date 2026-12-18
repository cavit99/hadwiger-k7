import PaperFour.EulerFailure
import PaperFour.ManyFailures
import PaperFour.RimCharge

namespace PaperFour.FailureCap
open C21 C21.Graph Finset
open scoped Classical
theorem failure_cap : ∀ (G : Graph) (W I L F : Finset (Fin G.n)) (p : Fin G.n → ℕ) (k : ℕ),
    6 ≤ k → 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6*I.card + 4*L.card + 8 →
    F ⊆ W → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) →
    (∀ v ∈ I, 7 ≤ G.deg v) → (∀ v ∈ I, G.deg v ≤ p v + (W ∩ G.neighbours v).card) →
    W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → Disjoint W L →
    (∀ v ∈ L, 7 ≤ G.deg v) → (∀ v ∈ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    F.card ≤ 2 := by
  intro G W I L F p k hk hineq hFW hno hdegI hboundI hW hclique hdisj hdegL hboundL hdisk
  by_contra hcard
  have hF : 3 ≤ F.card := Nat.succ_le_of_lt (lt_of_not_ge hcard)
  have hI : ∀ v ∈ I, 6 ≤ p v :=
    ManyFailures.many_failures G W I F p hW hFW hF hdegI hboundI hno
  obtain ⟨hL3, hfew⟩ := RimCharge.rim_charge G W L p hW hclique hdisj hdegL hboundL hdisk
  exact EulerFailure.euler_failure G.n I L p k hk hineq hL3 hfew hI

end PaperFour.FailureCap

#print axioms PaperFour.FailureCap.failure_cap
