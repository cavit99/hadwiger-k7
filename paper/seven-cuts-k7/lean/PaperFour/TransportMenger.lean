import PaperFour.TransportOrder
import C21.Linkage

namespace PaperFour.TransportMenger
open C21 C21.Graph Finset
open scoped Classical
theorem transport_menger : ∀ (G : Graph) (A E : Finset (Fin G.n)), E ⊆ A → (G.boundary A).card = 7 → (G.boundary E).card = 7 → KConnected 7 G → ∃ P : C21.Linkage.Packing G.graph ((A \ E) ∪ G.boundary A) (G.boundary A) (G.boundary E) 7, (∀ i, C21.Linkage.Trimmed (P.route i) (G.boundary A) (G.boundary E)) := by
  intro G A E hEA hA hE hconn
  have hsource : G.boundary A ⊆ (A \ E) ∪ G.boundary A := by
    intro v hv
    exact Finset.mem_union.mpr (Or.inr hv)
  have htarget : G.boundary E ⊆ (A \ E) ∪ G.boundary A :=
    (PaperFour.TransportHost.transport_host G A E hEA hA hE).1
  exact C21.Linkage.menger_paths G.graph ((A \ E) ∪ G.boundary A)
    (G.boundary A) (G.boundary E) 7 hsource htarget
    (PaperFour.TransportOrder.transport_order G A E hEA hA hE hconn)

end PaperFour.TransportMenger

#print axioms PaperFour.TransportMenger.transport_menger
