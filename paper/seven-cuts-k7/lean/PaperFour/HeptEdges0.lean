import PaperFour

namespace PaperFour.HeptEdges0
open C21 C21.Graph Finset
open scoped Classical
theorem hept_edges_0 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) → (∃ a ∈ X, G.graph.Adj (t 0) a) → (∃ a ∈ Y, G.graph.Adj (t 0) a) → (∃ a ∈ Z, G.graph.Adj (t 0) a) → (∃ a ∈ X, G.graph.Adj (t 1) a) → (∃ a ∈ Y, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 1) a) → (∃ a ∈ Z, G.graph.Adj (t 2) a) → (∃ a ∈ Z, G.graph.Adj (t 3) a) → (∃ a ∈ X, G.graph.Adj (t 4) a) → (∃ a ∈ Y, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 4) a) → (∃ a ∈ Z, G.graph.Adj (t 5) a) → (∃ a ∈ Z, G.graph.Adj (t 6) a) → (∃ a ∈ X, G.graph.Adj (t 2) a) → (∃ a ∈ Y, G.graph.Adj (t 5) a) → let B := fun i : Fin 10 => if h : i.val < 7 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else if i.val = 7 then X else if i.val = 8 then Y else Z; let touch := fun i j => ∃ x ∈ B i, ∃ y ∈ B j, G.graph.Adj x y; touch 7 8 ∧ touch 0 2 ∧ touch 0 3 ∧ touch 0 4 ∧ touch 0 5 ∧ touch 0 7 ∧ touch 0 8 ∧ touch 0 9 ∧ touch 1 3 ∧ touch 1 4 ∧ touch 1 5 ∧ touch 1 6 ∧ touch 1 7 ∧ touch 1 8 ∧ touch 1 9 ∧ touch 2 4 ∧ touch 2 5 ∧ touch 2 6 ∧ touch 2 9 ∧ touch 3 5 ∧ touch 3 6 ∧ touch 3 9 ∧ touch 4 6 ∧ touch 4 7 ∧ touch 4 8 ∧ touch 4 9 ∧ touch 5 9 ∧ touch 6 9 ∧ touch 2 7 ∧ touch 5 8 := by
  intro G t X Y Z ht hcycle hXY
  intro h0X h0Y h0Z h1X h1Y h1Z h2Z h3Z h4X h4Y h4Z h5Z h6Z h2X h5Y
  intro B touch
  let lift : Fin 7 → Fin 10 := fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  have hB (i : Fin 7) : B (lift i) = {t i} := by
    change (if h : i.val < 7 then ({t ⟨i.val, h⟩} : Finset (Fin G.n))
      else if i.val = 7 then X else if i.val = 8 then Y else Z) = {t i}
    rw [dif_pos i.isLt]
  have hBX : B 7 = X := rfl
  have hBY : B 8 = Y := rfl
  have hBZ : B 9 = Z := rfl
  have hterminal (i j : Fin 7) (hne : i ≠ j)
      (hn : ¬ (i + 1 = j ∨ j + 1 = i)) : touch (lift i) (lift j) := by
    have hadj : G.graph.Adj (t i) (t j) := by
      by_contra ha
      have hcomp : G.graphᶜ.Adj (t i) (t j) := ⟨fun he => hne (ht he), ha⟩
      exact hn ((hcycle i j).mp hcomp)
    refine ⟨t i, ?_, t j, ?_, hadj⟩
    · simpa only [hB i] using (Finset.mem_singleton_self (t i))
    · simpa only [hB j] using (Finset.mem_singleton_self (t j))
  have hout (i : Fin 7) (j : Fin 10) {A : Finset (Fin G.n)} (hA : B j = A)
      (h : ∃ a ∈ A, G.graph.Adj (t i) a) : touch (lift i) j := by
    obtain ⟨a, ha, hadj⟩ := h
    refine ⟨t i, ?_, a, ?_, hadj⟩
    · simpa only [hB i] using (Finset.mem_singleton_self (t i))
    · simpa only [hA] using ha
  have h78 : touch 7 8 := by
    change ∃ a ∈ B 7, ∃ b ∈ B 8, G.graph.Adj a b
    simpa only [hBX, hBY] using hXY
  exact ⟨h78,
    hterminal 0 2 (by decide) (by decide),
    hterminal 0 3 (by decide) (by decide),
    hterminal 0 4 (by decide) (by decide),
    hterminal 0 5 (by decide) (by decide),
    hout 0 7 hBX h0X,
    hout 0 8 hBY h0Y,
    hout 0 9 hBZ h0Z,
    hterminal 1 3 (by decide) (by decide),
    hterminal 1 4 (by decide) (by decide),
    hterminal 1 5 (by decide) (by decide),
    hterminal 1 6 (by decide) (by decide),
    hout 1 7 hBX h1X,
    hout 1 8 hBY h1Y,
    hout 1 9 hBZ h1Z,
    hterminal 2 4 (by decide) (by decide),
    hterminal 2 5 (by decide) (by decide),
    hterminal 2 6 (by decide) (by decide),
    hout 2 9 hBZ h2Z,
    hterminal 3 5 (by decide) (by decide),
    hterminal 3 6 (by decide) (by decide),
    hout 3 9 hBZ h3Z,
    hterminal 4 6 (by decide) (by decide),
    hout 4 7 hBX h4X,
    hout 4 8 hBY h4Y,
    hout 4 9 hBZ h4Z,
    hout 5 9 hBZ h5Z,
    hout 6 9 hBZ h6Z,
    hout 2 7 hBX h2X,
    hout 5 8 hBY h5Y⟩

end PaperFour.HeptEdges0

#print axioms PaperFour.HeptEdges0.hept_edges_0
