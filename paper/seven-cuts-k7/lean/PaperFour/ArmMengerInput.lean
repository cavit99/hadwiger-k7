import PaperFour.ArmMaskedCross
import PaperFour.ArmInternal
import PaperFour.ArmEscape

namespace PaperFour.ArmMengerInput
open C21 C21.Graph Finset
open scoped Classical
theorem arm_menger_input : ∀ (G : Graph) (A X Y S rSet : Finset (Fin G.n)), KConnected 7 G → 3 ≤ A.card → X.card = 3 → Y.card = 3 → rSet.card ≤ 1 → Disjoint A X → Disjoint A Y → S.card ≤ 2 → (∀ a ∈ A, ∀ z, G.graph.Adj a z → z ∈ A ∨ z ∈ X ∨ z ∈ Y ∨ z ∈ rSet) → ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → ∃ x ∈ X \ S, ∃ y ∈ Y \ S, Within H (fun z => z ∈ (A ∪ X ∪ Y) \ S) x y := by
  intro G A X Y S rSet hK hA hX hY hr hAX hAY hS hAdj H hH
  have hNonempty : (A \ S).Nonempty := by
    by_cases hn : (A \ S).Nonempty
    · exact hn
    · have hsub : A ⊆ S := by
        intro u hu
        by_contra huS
        exact hn ⟨u, Finset.mem_sdiff.mpr ⟨hu, huS⟩⟩
      have hcard : A.card ≤ S.card := Finset.card_le_card hsub
      omega
  obtain ⟨a, ha⟩ := hNonempty
  let C := {u ∈ A \ S | Within G.graph (fun z => z ∈ A \ S) a u}
  have hCA : C ⊆ A \ S := by
    intro u hu
    dsimp only [C] at hu
    exact (Finset.mem_filter.mp hu).1
  have hInternal : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y :=
    PaperFour.ArmInternal.arm_internal G A S a ha
  have hAdjSwap :
      ∀ u ∈ A, ∀ z, G.graph.Adj u z → z ∈ A ∨ z ∈ Y ∨ z ∈ X ∨ z ∈ rSet := by
    intro u hu z huz
    rcases hAdj u hu z huz with hz | hz | hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inr hz))
  have hCX : ∃ u ∈ C, ∃ x ∈ X \ S, G.graph.Adj u x :=
    PaperFour.ArmEscape.arm_escape G A Y X S rSet hK hA hY hX hr hAY hAX hS
      hAdjSwap a ha
  have hCY : ∃ u ∈ C, ∃ y ∈ Y \ S, G.graph.Adj u y :=
    PaperFour.ArmEscape.arm_escape G A X Y S rSet hK hA hX hY hr hAX hAY hS
      hAdj a ha
  exact PaperFour.ArmMaskedCross.arm_masked_cross G A X Y S C H hH hCA hInternal hCX hCY

end PaperFour.ArmMengerInput

#print axioms PaperFour.ArmMengerInput.arm_menger_input
