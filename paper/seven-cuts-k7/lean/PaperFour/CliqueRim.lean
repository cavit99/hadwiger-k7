import PaperFour

namespace PaperFour.CliqueRim
open C21 C21.Graph Finset
open scoped Classical
theorem clique_rim : ∀ (G : Graph) (W L : Finset (Fin G.n)), W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) →
    Disjoint W L → (∀ y ∈ L, ∀ x ∈ W, G.graph.Adj y x) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    L.card ≤ 2 := by
  intro G W L hW hcl hdis hcom hbound
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [hW]; exact Nat.zero_lt_succ 3)
  have hXcard : (W.erase w).card = 3 := by
    rw [card_erase_of_mem hw, hW]
  have hXcl : ∀ u ∈ W.erase w, ∀ v ∈ W.erase w, u ≠ v → G.graph.Adj u v := by
    intro u hu v hv huv
    exact hcl u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv
  have hY : ∀ y ∈ insert w L, ∀ x ∈ W.erase w, G.graph.Adj y x := by
    intro y hy x hx
    rcases mem_insert.mp hy with hyw | hyl
    · rw [hyw]
      exact hcl w hw x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
    · exact hcom y hyl x (mem_erase.mp hx).2
  have hYcard : (insert w L).card ≤ 3 :=
    hbound (W.erase w) hXcard hXcl (insert w L) hY
  have hwL : w ∉ L := by
    intro h
    have hinter : w ∈ W ∩ L := mem_inter.mpr ⟨hw, h⟩
    rw [disjoint_iff_inter_eq_empty.mp hdis] at hinter
    simp at hinter
  have hins : (insert w L).card = L.card + 1 := by
    rw [card_insert_eq_ite, ite_eq_right hwL]
  have hsucc : L.card.succ ≤ 3 := by
    rw [Nat.succ_eq_add_one, ← hins]
    exact hYcard
  exact Nat.le_of_lt_succ (Nat.lt_of_succ_le hsucc)

end PaperFour.CliqueRim

#print axioms PaperFour.CliqueRim.clique_rim
