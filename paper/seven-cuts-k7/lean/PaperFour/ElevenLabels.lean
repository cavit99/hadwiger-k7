import PaperFour

namespace PaperFour.ElevenLabels
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_labels : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∀ i, t i ∈ M i) → let B := fun i : Fin 11 => if h : i.val < 7 then M ⟨i.val,h⟩ else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else R; let inc := fun i : Fin 7 => (⟨i.val, by omega⟩ : Fin 11); let touch := fun i j : Fin 11 => (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b); (∀ i j : Fin 7, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → touch (inc i) (inc j)) := by
  intro G t M X Y Z R ht hc hm
  dsimp only
  intro i j hij hs hp
  have hadj : G.graph.Adj (t i) (t j) := by
    by_contra hn
    have hcomp : G.graphᶜ.Adj (t i) (t j) := ⟨fun e => hij (ht e), hn⟩
    exact ((hc i j).mp hcomp).elim hs hp
  refine ⟨t i, ?_, t j, ?_, hadj⟩
  · simpa only [dif_pos i.isLt] using hm i
  · simpa only [dif_pos j.isLt] using hm j

end PaperFour.ElevenLabels

#print axioms PaperFour.ElevenLabels.eleven_labels
