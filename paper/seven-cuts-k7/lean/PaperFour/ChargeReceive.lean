import PaperFour

namespace PaperFour.ChargeReceive
open C21 C21.Graph Finset
open scoped Classical
theorem inter_neighbours_indep (G : Graph) {Z : Finset (Fin G.n)}
    (hZ : G.graph.IsIndepSet (↑Z : Set (Fin G.n))) (v : Fin G.n) :
    G.graph.IsIndepSet (↑(Z ∩ G.neighbours v) : Set (Fin G.n)) := by
  unfold SimpleGraph.IsIndepSet at hZ ⊢
  intro a ha b hb hne
  simp only [Finset.mem_coe, Finset.mem_inter] at ha hb
  exact hZ (Finset.mem_coe.mpr ha.1) (Finset.mem_coe.mpr hb.1) hne

theorem charge_receive : ∀ (G : Graph) (Z : Finset (Fin G.n)), G.graph.IsIndepSet (↑Z : Set (Fin G.n)) →
    (∀ v, ∀ S ⊆ G.neighbours v, G.graph.IsIndepSet (↑S : Set (Fin G.n)) → S.card + 5 ≤ G.deg v) →
    ∀ v, (Z ∩ G.neighbours v).card + 5 ≤ G.deg v := by
  intro G Z hZ h v
  exact h v (Z ∩ G.neighbours v) Finset.inter_subset_right (inter_neighbours_indep G hZ v)

end PaperFour.ChargeReceive

#print axioms PaperFour.ChargeReceive.charge_receive
