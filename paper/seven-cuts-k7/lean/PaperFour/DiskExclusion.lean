import PaperFour.DiskDegreeConflict

namespace PaperFour.DiskExclusion
open C21 C21.Graph Finset
open scoped Classical
theorem disk_exclusion : ∀ (G : Graph) (E W : Finset (Fin G.n)), KConnected 7 G → 3 ≤ E.card → (G.boundary E).card = 7 → W ⊆ G.boundary E → W.card = 4 → ∀ disk : Finset (Fin G.n) → Finset (Fin G.n) → Prop, let D := G.boundary E \ W; let d := fun x => (E ∩ G.neighbours x).card; let m := ∑ x ∈ E, d x; (disk E D → (m + 2 * (∑ x ∈ D, d x)) ≤ 6 * E.card) → (disk E W → (m + 2 * (∑ x ∈ W, d x)) ≤ 6 * E.card + 2) → disk E D → ¬ disk E W := by
  intro G E W hG hE hBoundary hSubset hCard disk
  dsimp only
  intro boundD boundW diskD diskW
  exact PaperFour.DiskDegreeConflict.disk_degree_conflict
    G E W hG hE hBoundary hSubset hCard (boundD diskD) (boundW diskW)

end PaperFour.DiskExclusion

#print axioms PaperFour.DiskExclusion.disk_exclusion
