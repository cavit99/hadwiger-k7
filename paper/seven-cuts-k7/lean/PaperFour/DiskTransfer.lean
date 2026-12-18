import PaperFour.DiskOverlap
import PaperFour.MinimalBoundary

namespace PaperFour.DiskTransfer
open C21 C21.Graph Finset
open scoped Classical
theorem disk_transfer : ∀ (G : Graph) (E X Y : Finset (Fin G.n)) (e : ℕ), 3 ≤ E.card → (G.boundary E).card = 7 →
    (∀ Z ⊂ E, 2 ≤ Z.card → 7 < (G.boundary Z).card) →
    X ⊆ G.boundary E → Y ⊆ G.boundary E → X.card = 4 → Y.card = 4 →
    7 * E.card ≤ 2*e + ∑ t ∈ G.boundary E, (E ∩ G.neighbours t).card →
    e + (∑ t ∈ X, (E ∩ G.neighbours t).card) ≤ 3*E.card+1 →
    e + (∑ t ∈ Y, (E ∩ G.neighbours t).card) ≤ 3*E.card+1 → 3 ≤ (X ∩ Y).card := by
  intro G E X Y e hE hB hmin hX hY hXc hYc hsum hXe hYe
  refine PaperFour.DiskOverlap.disk_overlap G.n (G.boundary E) X Y
    (fun t => (E ∩ G.neighbours t).card) E.card e hB hX hY hXc hYc hE ?_ hsum hXe hYe
  intro t ht
  refine And.intro ?_ ?_
  · exact PaperFour.MinimalBoundary.double_boundary G E hE hB hmin t ht
  · apply Finset.card_le_card
    intro x hx
    exact Finset.mem_of_mem_inter_left hx

end PaperFour.DiskTransfer

#print axioms PaperFour.DiskTransfer.disk_transfer
