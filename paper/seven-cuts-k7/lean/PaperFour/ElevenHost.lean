import PaperFour.ElevenBags
import PaperFour.ElevenLabels
import PaperFour.ElevenSees
import PaperFour.ElevenLift

namespace PaperFour.ElevenHost
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_host : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → ((∀ i, t i ∈ M i) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j))) → ((X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, Disjoint (M i) X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, Disjoint (M i) Y)) ∧ (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, Disjoint (M i) Z)) ∧ (R.Nonempty ∧ (∀ u ∈ R, ∀ v ∈ R, Within G.graph (fun z => z ∈ R) u v) ∧ (∀ i, Disjoint (M i) R)) ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint X R ∧ Disjoint Y Z ∧ Disjoint Y R ∧ Disjoint Z R) → let pair := fun X Y : Finset (Fin G.n) => (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); pair X Y → pair Z R → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t M X Y Z R ht hcycle hM hsets
  dsimp only
  intro hXY hZR
  let B : Fin 11 → Finset (Fin G.n) := fun i =>
    if h : (i : ℕ) < 7 then M ⟨(i : ℕ), h⟩
    else if (i : ℕ) = 7 then X
    else if (i : ℕ) = 8 then Y
    else if (i : ℕ) = 9 then Z else R
  have hB := PaperFour.ElevenBags.eleven_bags G t M X Y Z R hM hsets
  have hlabels := PaperFour.ElevenLabels.eleven_labels G t M X Y Z R ht hcycle hM.1
  have hsees := PaperFour.ElevenSees.eleven_sees G t M X Y Z R hXY hZR
  exact PaperFour.ElevenLift.eleven_lift G B hB hlabels hsees.1 hsees.2

end PaperFour.ElevenHost

#print axioms PaperFour.ElevenHost.eleven_host
