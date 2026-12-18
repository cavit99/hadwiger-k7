import PaperFour.SideDegrees

namespace PaperFour.DiskDegreeConflict
open C21 C21.Graph Finset
open scoped Classical
open scoped BigOperators in
theorem disk_degree_conflict : ∀ (G : Graph) (E W : Finset (Fin G.n)), KConnected 7 G → 3 ≤ E.card → (G.boundary E).card = 7 → W ⊆ G.boundary E → W.card = 4 → let D := G.boundary E \ W; let d := fun x => (E ∩ G.neighbours x).card; let m := ∑ x ∈ E, d x; (m + 2 * (∑ x ∈ D, d x)) ≤ 6 * E.card → (m + 2 * (∑ x ∈ W, d x)) ≤ 6 * E.card + 2 → False := by
  classical
  intro G E W hK hE _hT hW _hWcard D d m hD hWdeg
  have hEn : E.Nonempty := Finset.card_pos.mp (by omega)
  have hSide : 7 * E.card ≤ m + ∑ x ∈ G.boundary E, d x :=
    PaperFour.SideDegrees.side_degrees G E (G.boundary E) hK hEn rfl
  have hSplit :
      (∑ x ∈ D, d x) + (∑ x ∈ W, d x) = ∑ x ∈ G.boundary E, d x := by
    apply Finset.sum_sdiff
    exact hW
  rw [← hSplit] at hSide
  have hDouble := Nat.mul_le_mul_left 2 hSide
  omega

end PaperFour.DiskDegreeConflict

#print axioms PaperFour.DiskDegreeConflict.disk_degree_conflict
