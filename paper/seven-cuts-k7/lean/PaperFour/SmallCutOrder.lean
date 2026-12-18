import PaperFour.Order

namespace PaperFour.SmallCutOrder
open C21 C21.Graph Finset
open scoped Classical
theorem cut_nonedge (G : Graph) (T : Finset (Fin G.n)) (hcut : PaperFour.Cut G T) :
    ∃ u v, u ≠ v ∧ ¬G.graph.Adj u v := by
  obtain ⟨A, hA, _, hbound, ⟨b, hbA, hbT⟩⟩ := hcut
  obtain ⟨a, ha⟩ := hA
  refine ⟨a, b, ?_, ?_⟩
  · rintro rfl
    exact hbA ha
  · intro hadj
    apply hbT
    apply hbound
    rw [mem_vertexBoundary]
    exact ⟨hbA, ⟨a, ha, hadj⟩⟩

theorem cut_connected : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → PaperFour.Cut G T → KConnected 7 G := by
  intro G T hcrit hcut
  exact (PaperFour.Order.noncomplete_order G hcrit (cut_nonedge G T hcut)).1

end PaperFour.SmallCutOrder

#print axioms PaperFour.SmallCutOrder.cut_connected
