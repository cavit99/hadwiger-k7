import PaperFour.FailureCap
import PaperFour.SideDegrees

namespace PaperFour.FailureGeometry
open C21 C21.Graph Finset
open scoped Classical
theorem failure_geometry : ∀ (G : Graph) (W I L F : Finset (Fin G.n)) (p : Fin G.n → ℕ) (k : ℕ),
    KConnected 7 G → 6 ≤ k → 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6*I.card + 4*L.card + 8 →
    F ⊆ W → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) →
    (∀ v ∈ I, G.deg v ≤ p v + (W ∩ G.neighbours v).card) →
    W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → Disjoint W L →
    (∀ v ∈ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    F.card ≤ 2 := by
  intro G W I L F p k hK hk hsum hFW hIF hI hW hclique hWL hL hcommon
  have hdegree (v : Fin G.n) : 7 ≤ G.deg v :=
    PaperFour.SideDegrees.deg_ge_seven G hK v
  exact PaperFour.FailureCap.failure_cap G W I L F p k hk hsum hFW hIF
    (fun v _ => hdegree v) hI hW hclique hWL (fun v _ => hdegree v) hL hcommon

end PaperFour.FailureGeometry

#print axioms PaperFour.FailureGeometry.failure_geometry
