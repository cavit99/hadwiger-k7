import PaperFour

namespace PaperFour.ElevenSees
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_sees : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), let pair := fun X Y : Finset (Fin G.n) => (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); pair X Y → pair Z R → let B := fun i : Fin 11 => if h : i.val < 7 then M ⟨i.val,h⟩ else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else R; let inc := fun i : Fin 7 => (⟨i.val, by omega⟩ : Fin 11); let touch := fun i j : Fin 11 => (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b); let sees := fun a b : Fin 11 => touch a b ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), touch (inc i) a ∧ touch (inc i) b) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), touch (inc i) a ∨ touch (inc i) b); sees 7 8 ∧ sees 9 10 := by
  intro G t M X Y Z R pair hXY hZR B inc touch sees
  have hBi (i : Fin 7) : B (inc i) = M i := by
    change (if h : i.val < 7 then M ⟨i.val, h⟩
      else if i.val = 7 then X else if i.val = 8 then Y
      else if i.val = 9 then Z else R) = M i
    rw [dif_pos i.isLt]
  have hB7 : B 7 = X := by first | rfl | norm_num [B]
  have hB8 : B 8 = Y := by first | rfl | norm_num [B]
  have hB9 : B 9 = Z := by first | rfl | norm_num [B]
  have hB10 : B 10 = R := by first | rfl | norm_num [B]
  simp only [sees, touch, hBi, hB7, hB8, hB9, hB10]
  exact ⟨hXY, hZR⟩

end PaperFour.ElevenSees

#print axioms PaperFour.ElevenSees.eleven_sees
