import PaperFour.Bundle
import PaperFour.BoundarySize
import PaperFour.DiskTripleImage

namespace PaperFour.DiskTriplePaint
open C21 C21.Graph Finset
open scoped Classical
theorem disk_triple_paint : ∀ (G : Graph) (E W : Finset (Fin G.n)), G.Critical → KConnected 7 G → (G.boundary E).card = 7 → PaperFour.Cut G (G.boundary E) → E.Nonempty → W ⊆ G.boundary E → W.card = 4 → (∃ I ⊆ W, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → ∃ g : Fin G.n → Fin 6, (∀ x ∉ E, ∀ y ∉ E, G.graph.Adj x y → g x ≠ g y) ∧ (W.image g).card ≤ 2 := by
  intro G E W hcrit hK hboundary hcut hE hW hWcard htriple
  obtain ⟨I, hIW, hIcard, hIind⟩ := htriple
  obtain ⟨a, ha⟩ := hE
  have hI : I.Nonempty := Finset.card_pos.mp (by rw [hIcard]; decide)
  obtain ⟨g, i, hproper, hclass⟩ :=
    PaperFour.Bundle.component_exact G (G.boundary E) I hcrit hK hboundary
      hcut (hIW.trans hW) hI hIind a
      (PaperFour.BoundarySize.not_mem_boundary_self ha)
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hproper x
      (fun p => hx (PaperFour.BoundarySize.within_off_boundary_mem ha p)) y
      (fun p => hy (PaperFour.BoundarySize.within_off_boundary_mem ha p)) hxy
  · apply PaperFour.DiskTripleImage.disk_triple_image G.n W I g i hIW hWcard hIcard
    intro x hx
    exact (hclass x (hW (hIW hx))).2 hx

end PaperFour.DiskTriplePaint

#print axioms PaperFour.DiskTriplePaint.disk_triple_paint
