import PaperFour.ArmSmall
import PaperFour.ArmComponent
import PaperFour.ArmBoundary

namespace PaperFour.ArmEscape
open C21 C21.Graph Finset
open scoped Classical
theorem arm_escape : ∀ (G : Graph) (A X Y S rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → S.card ≤ 2 → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ a ∈ A \ S, let C := (A \ S).filter (fun u => Within G.graph (fun z => z ∈ A \ S) a u); (∃ u ∈ C, ∃ x ∈ Y \ S, G.graph.Adj u x) := by
  classical
  intro G A X Y S rSet hk _ hX hY hr _ hAY hS hadj a ha
  let C := (A \ S).filter (fun u => Within G.graph (fun z => z ∈ A \ S) a u)
  change ∃ u ∈ C, ∃ x ∈ Y \ S, G.graph.Adj u x
  by_contra hno
  have hcomponent := PaperFour.ArmComponent.arm_component G A S a ha
  have haC : a ∈ C := hcomponent.1
  have hCA : C ⊆ A \ S := hcomponent.2.1
  have hbound : G.boundary C ⊆ S ∪ rSet ∪ X :=
    PaperFour.ArmBoundary.arm_boundary G A X Y S rSet hadj C hCA
      hcomponent.2.2.2 hno
  have hex : ∃ y ∈ Y, y ∉ S := by
    by_contra hn
    have hsub : Y ⊆ S := by
      intro y hy
      by_contra hyS
      exact hn ⟨y, hy, hyS⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨y, hyY, hyS⟩ := hex
  have hyC : y ∉ C := by
    intro hy
    exact (Finset.disjoint_left.mp hAY) (Finset.mem_sdiff.mp (hCA hy)).1 hyY
  have hybound : y ∈ G.boundary C :=
    PaperFour.ArmSmall.arm_small G C S X rSet hk ⟨a, haC⟩ hS hr hX hbound y hyC
  have hycontact : y ∉ C ∧ ∃ u ∈ C, G.graph.Adj u y := by
    first
    | exact (mem_vertexBoundary G.graph C y).mp hybound
    | simpa only [C21.Graph.boundary, mem_vertexBoundary] using hybound
    | simpa [C21.Graph.boundary, vertexBoundary] using hybound
  obtain ⟨u, hu, huy⟩ := hycontact.2
  exact hno ⟨u, hu, y, Finset.mem_sdiff.mpr ⟨hyY, hyS⟩, huy⟩

end PaperFour.ArmEscape

#print axioms PaperFour.ArmEscape.arm_escape
