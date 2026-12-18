import PaperFour

namespace PaperFour.HeptEdges2
open C21 C21.Graph Finset
open scoped Classical
theorem hept_edges_2 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) → (∃ a ∈ Z, ∃ b ∈ W, G.graph.Adj a b) → (∃ a ∈ X, G.graph.Adj (t 0) a) → (∃ a ∈ Y, G.graph.Adj (t 0) a) → (∃ a ∈ Z, G.graph.Adj (t 0) a) → (∃ a ∈ W, G.graph.Adj (t 0) a) → (∃ a ∈ X, G.graph.Adj (t 1) a) → (∃ a ∈ Y, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 1) a) → (∃ a ∈ W, G.graph.Adj (t 1) a) → (∃ a ∈ X, G.graph.Adj (t 4) a) → (∃ a ∈ Y, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 4) a) → (∃ a ∈ W, G.graph.Adj (t 4) a) → (∃ a ∈ X, G.graph.Adj (t 2) a) → (∃ a ∈ Z, G.graph.Adj (t 2) a) → (∃ a ∈ Y, G.graph.Adj (t 3) a) → (∃ a ∈ W, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 5) a) → (∃ a ∈ Z, G.graph.Adj (t 5) a) → (∃ a ∈ Y, G.graph.Adj (t 6) a) → (∃ a ∈ W, G.graph.Adj (t 6) a) → let B := fun i : Fin 11 => if h : i.val < 7 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else W; let touch := fun i j => ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y; touch 7 8 ∧ touch 9 10 ∧ touch 0 2 ∧ touch 0 3 ∧ touch 0 4 ∧ touch 0 5 ∧ touch 0 7 ∧ touch 0 8 ∧ touch 0 9 ∧ touch 0 10 ∧ touch 1 3 ∧ touch 1 4 ∧ touch 1 5 ∧ touch 1 6 ∧ touch 1 7 ∧ touch 1 8 ∧ touch 1 9 ∧ touch 1 10 ∧ touch 2 4 ∧ touch 2 5 ∧ touch 2 6 ∧ touch 3 5 ∧ touch 3 6 ∧ touch 4 6 ∧ touch 4 7 ∧ touch 4 8 ∧ touch 4 9 ∧ touch 4 10 ∧ touch 2 7 ∧ touch 2 9 ∧ touch 3 8 ∧ touch 3 10 ∧ touch 5 7 ∧ touch 5 9 ∧ touch 6 8 ∧ touch 6 10 := by
  intro G t X Y Z W ht hcycle hXY hZW
  intro h0X h0Y h0Z h0W h1X h1Y h1Z h1W h4X h4Y h4Z h4W
  intro h2X h2Z h3Y h3W h5X h5Z h6Y h6W
  let B := fun i : Fin 11 =>
    if h : i.val < 7 then ({t ⟨i.val, h⟩} : Finset (Fin G.n))
    else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else W
  let touch := fun i j => ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y
  let widen (i : Fin 7) : Fin 11 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  have hB (i : Fin 7) : B (widen i) = {t i} := by
    dsimp only [B, widen]
    rw [dif_pos i.isLt] <;> rfl
  have b7 : B 7 = X := by first | rfl | norm_num [B]
  have b8 : B 8 = Y := by first | rfl | norm_num [B]
  have b9 : B 9 = Z := by first | rfl | norm_num [B]
  have b10 : B 10 = W := by first | rfl | norm_num [B]
  have terminal (i j : Fin 7) (hne : i ≠ j)
      (hnonconsecutive : ¬ (i + 1 = j ∨ j + 1 = i)) : touch (widen i) (widen j) := by
    have hadj : G.graph.Adj (t i) (t j) := by
      by_contra hn
      have hc : G.graphᶜ.Adj (t i) (t j) := ⟨fun he => hne (ht he), hn⟩
      exact hnonconsecutive ((hcycle i j).mp hc)
    unfold touch
    rw [hB i, hB j]
    exact ⟨t i, by simp, t j, by simp, hadj⟩
  have contact (i : Fin 7) (j : Fin 11) (A : Finset (Fin G.n)) (hj : B j = A)
      (ha : ∃ y ∈ A, G.graph.Adj (t i) y) : touch (widen i) j := by
    obtain ⟨y, hy, hadj⟩ := ha
    unfold touch
    rw [hB i, hj]
    exact ⟨t i, by simp, y, hy, hadj⟩
  have h78 : touch 7 8 := by simpa only [touch, b7, b8] using hXY
  have h910 : touch 9 10 := by simpa only [touch, b9, b10] using hZW
  exact ⟨h78, h910,
    terminal 0 2 (by decide) (by decide),
    terminal 0 3 (by decide) (by decide),
    terminal 0 4 (by decide) (by decide),
    terminal 0 5 (by decide) (by decide),
    contact 0 7 X b7 h0X, contact 0 8 Y b8 h0Y,
    contact 0 9 Z b9 h0Z, contact 0 10 W b10 h0W,
    terminal 1 3 (by decide) (by decide),
    terminal 1 4 (by decide) (by decide),
    terminal 1 5 (by decide) (by decide),
    terminal 1 6 (by decide) (by decide),
    contact 1 7 X b7 h1X, contact 1 8 Y b8 h1Y,
    contact 1 9 Z b9 h1Z, contact 1 10 W b10 h1W,
    terminal 2 4 (by decide) (by decide),
    terminal 2 5 (by decide) (by decide),
    terminal 2 6 (by decide) (by decide),
    terminal 3 5 (by decide) (by decide),
    terminal 3 6 (by decide) (by decide),
    terminal 4 6 (by decide) (by decide),
    contact 4 7 X b7 h4X, contact 4 8 Y b8 h4Y,
    contact 4 9 Z b9 h4Z, contact 4 10 W b10 h4W,
    contact 2 7 X b7 h2X, contact 2 9 Z b9 h2Z,
    contact 3 8 Y b8 h3Y, contact 3 10 W b10 h3W,
    contact 5 7 X b7 h5X, contact 5 9 Z b9 h5Z,
    contact 6 8 Y b8 h6Y, contact 6 10 W b10 h6W⟩

end PaperFour.HeptEdges2

#print axioms PaperFour.HeptEdges2.hept_edges_2
