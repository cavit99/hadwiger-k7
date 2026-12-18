import PaperFour.TransportMenger
import PaperFour.PackingSupport

namespace PaperFour.TransportSupport
open C21 C21.Graph Finset
open scoped Classical
theorem transport_support : ∀ (G : Graph) (A E : Finset (Fin G.n)), E ⊆ A → (G.boundary A).card = 7 → (G.boundary E).card = 7 → ∀ P : C21.Linkage.Packing G.graph ((A \ E) ∪ G.boundary A) (G.boundary A) (G.boundary E) 7, (∀ i, C21.Linkage.Trimmed (P.route i) (G.boundary A) (G.boundary E)) → ∀ i, (P.route i).walk.support.toFinset ⊆ insert (P.route i).start (A \ E) := by
  intro G A E _ _ _ P htrim i x hx
  classical
  have hvisits : (P.route i).visits x := by
    change x ∈ (P.route i).walk.support
    simpa only [List.mem_toFinset] using hx
  have hW : x ∈ (A \ E) ∪ G.boundary A := P.support i x hvisits
  apply Finset.mem_insert.mpr
  rcases Finset.mem_union.mp hW with hAE | hboundary
  · exact Or.inr hAE
  · left
    first
    | exact (htrim i).first x hvisits hboundary
    | exact ((htrim i).first x hvisits hboundary).symm

end PaperFour.TransportSupport

#print axioms PaperFour.TransportSupport.transport_support
