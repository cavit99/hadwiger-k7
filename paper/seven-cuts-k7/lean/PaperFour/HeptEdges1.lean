import PaperFour

namespace PaperFour.HeptEdges1
open C21 C21.Graph Finset
open scoped Classical
theorem hept_edges_1 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) → (∃ a ∈ X, G.graph.Adj (t 0) a) → (∃ a ∈ Y, G.graph.Adj (t 0) a) → (∃ a ∈ Z, G.graph.Adj (t 0) a) → (∃ a ∈ X, G.graph.Adj (t 1) a) → (∃ a ∈ Y, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 2) a) → (∃ a ∈ Z, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 4) a) → (∃ a ∈ Y, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 5) a) → (∃ a ∈ Z, G.graph.Adj (t 6) a) → (∃ a ∈ X, G.graph.Adj (t 2) a) → (∃ a ∈ X, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 5) a) → (∃ a ∈ X, G.graph.Adj (t 6) a) → let B := fun i : Fin 10 => if h : i.val < 7 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else if i.val = 7 then X else if i.val = 8 then Y else Z; let touch := fun i j => ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y; touch 7 8 ∧ touch 0 2 ∧ touch 0 3 ∧ touch 0 4 ∧ touch 0 5 ∧ touch 0 7 ∧ touch 0 8 ∧ touch 0 9 ∧ touch 1 3 ∧ touch 1 4 ∧ touch 1 5 ∧ touch 1 6 ∧ touch 1 7 ∧ touch 1 8 ∧ touch 1 9 ∧ touch 2 4 ∧ touch 2 5 ∧ touch 2 6 ∧ touch 2 9 ∧ touch 3 5 ∧ touch 3 6 ∧ touch 3 9 ∧ touch 4 6 ∧ touch 4 7 ∧ touch 4 8 ∧ touch 4 9 ∧ touch 5 9 ∧ touch 6 9 ∧ touch 2 7 ∧ touch 3 7 ∧ touch 5 7 ∧ touch 6 7 := by
  intro G t X Y Z hinj hcycle hXY h0X h0Y h0Z h1X h1Y h1Z h2Z h3Z
    h4X h4Y h4Z h5Z h6Z h2X h3X h5X h6X
  intro B touch
  let lift7 (i : Fin 7) : Fin 10 :=
    ⟨i.val, Nat.lt_trans i.isLt (by decide : 7 < 10)⟩
  have hB (i : Fin 7) : B (lift7 i) = {t i} := by
    change (if h : i.val < 7 then ({t ⟨i.val, h⟩} : Finset (Fin G.n))
      else if i.val = 7 then X else if i.val = 8 then Y else Z) = {t i}
    rw [dif_pos i.isLt] <;> rfl
  have hX : B 7 = X := by
    simp only [B, dif_neg (by decide : ¬ (7 : Fin 10).val < 7),
      if_pos (by decide : (7 : Fin 10).val = 7)]
  have hY : B 8 = Y := by
    simp only [B, dif_neg (by decide : ¬ (8 : Fin 10).val < 7),
      if_neg (by decide : ¬ (8 : Fin 10).val = 7),
      if_pos (by decide : (8 : Fin 10).val = 8)]
  have hZ : B 9 = Z := by
    simp only [B, dif_neg (by decide : ¬ (9 : Fin 10).val < 7),
      if_neg (by decide : ¬ (9 : Fin 10).val = 7),
      if_neg (by decide : ¬ (9 : Fin 10).val = 8)]
  have terminals (i j : Fin 7) (hne : i ≠ j)
      (hn : ¬ (i + 1 = j ∨ j + 1 = i)) : touch (lift7 i) (lift7 j) := by
    have hadj : G.graph.Adj (t i) (t j) := by
      by_contra h
      have hc : G.graphᶜ.Adj (t i) (t j) := by
        change t i ≠ t j ∧ ¬ G.graph.Adj (t i) (t j)
        exact ⟨fun e => hne (hinj e), h⟩
      exact hn ((hcycle i j).mp hc)
    change ∃ x ∈ B (lift7 i), ∃ y ∈ B (lift7 j), G.graph.Adj x y
    rw [hB i, hB j]
    exact ⟨t i, mem_singleton_self (t i), t j, mem_singleton_self (t j), hadj⟩
  have contact (i : Fin 7) (j : Fin 10) {S : Finset (Fin G.n)}
      (hS : B j = S) (h : ∃ a ∈ S, G.graph.Adj (t i) a) :
      touch (lift7 i) j := by
    change ∃ x ∈ B (lift7 i), ∃ y ∈ B j, G.graph.Adj x y
    rw [hB i, hS]
    obtain ⟨a, ha, hadj⟩ := h
    exact ⟨t i, mem_singleton_self (t i), a, ha, hadj⟩
  have xy : touch 7 8 := by
    change ∃ x ∈ B 7, ∃ y ∈ B 8, G.graph.Adj x y
    rw [hX, hY]
    exact hXY
  exact ⟨xy,
    terminals 0 2 (by decide) (by decide),
    terminals 0 3 (by decide) (by decide),
    terminals 0 4 (by decide) (by decide),
    terminals 0 5 (by decide) (by decide),
    contact 0 7 hX h0X,
    contact 0 8 hY h0Y,
    contact 0 9 hZ h0Z,
    terminals 1 3 (by decide) (by decide),
    terminals 1 4 (by decide) (by decide),
    terminals 1 5 (by decide) (by decide),
    terminals 1 6 (by decide) (by decide),
    contact 1 7 hX h1X,
    contact 1 8 hY h1Y,
    contact 1 9 hZ h1Z,
    terminals 2 4 (by decide) (by decide),
    terminals 2 5 (by decide) (by decide),
    terminals 2 6 (by decide) (by decide),
    contact 2 9 hZ h2Z,
    terminals 3 5 (by decide) (by decide),
    terminals 3 6 (by decide) (by decide),
    contact 3 9 hZ h3Z,
    terminals 4 6 (by decide) (by decide),
    contact 4 7 hX h4X,
    contact 4 8 hY h4Y,
    contact 4 9 hZ h4Z,
    contact 5 9 hZ h5Z,
    contact 6 9 hZ h6Z,
    contact 2 7 hX h2X,
    contact 3 7 hX h3X,
    contact 5 7 hX h5X,
    contact 6 7 hX h6X⟩

end PaperFour.HeptEdges1

#print axioms PaperFour.HeptEdges1.hept_edges_1
