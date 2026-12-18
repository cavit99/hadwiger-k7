import PaperFour.TriangleBags
import PaperFour.TriangleEdges
import PaperFour.BagModel

namespace PaperFour.TriangleLift
open C21 C21.Graph Finset
open scoped Classical
theorem triangle_lift : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (B : Fin 4 → Finset (Fin G.n)), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → ((∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j))) → (∀ i j, t i ∉ B j) → (∀ i j, i ≠ j → (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b)) → (∀ i j, ∃ x ∈ B j, G.graph.Adj (t i) x) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t B ht hB hav hBB htB
  let M := fun i : Fin 7 =>
    if h : i.val < 3 then ({t ⟨i.val, h⟩} : Finset (Fin G.n))
    else B ⟨i.val - 3, by omega⟩
  obtain ⟨hne, hconn, hdisj⟩ :=
    PaperFour.TriangleBags.triangle_bags G t B ht hB hav
  exact PaperFour.BagModel.bag_model G M hne hconn hdisj
    (PaperFour.TriangleEdges.triangle_edges G t B ht hBB htB)

end PaperFour.TriangleLift

#print axioms PaperFour.TriangleLift.triangle_lift
