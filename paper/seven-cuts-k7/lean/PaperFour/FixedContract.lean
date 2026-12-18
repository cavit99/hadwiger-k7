import PaperFour.ReachBlock

namespace PaperFour.FixedContract
open C21 C21.Graph Finset
open scoped Classical
theorem fixed_contract : ∀ (G : Graph) (q : ℕ) (B U W : Finset (Fin G.n)) (f : Fin G.n → Fin q) (s i j : Fin q),
    s ≠ i → s ≠ j → W.card = 3 → Disjoint W B → (∀ x ∈ U, f x = s) → (∀ x ∈ W, f x = i) →
    (∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun v => v ∉ B ∧ (f v = i ∨ f v = j)) x y) →
    ∃ C : Finset (Fin G.n), W ⊆ C ∧ Disjoint C B ∧ Disjoint C U ∧
      (G.graph.induce (↑C : Set (Fin G.n))).Connected ∧ (∃ x ∈ C, ∃ y ∈ C, x ≠ y) ∧
      (∀ x ∈ C, f x = i ∨ f x = j) ∧
      ∀ x ∈ C, ∀ y ∉ B, y ∉ C → G.graph.Adj x y → f y ≠ i ∧ f y ≠ j := by
  intro G q B U W f s i j hsi hsj hWcard hWB hU hWi hW
  let P : Fin G.n → Prop := fun v => v ∉ B ∧ (f v = i ∨ f v = j)
  have hWpos : 0 < W.card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hWpos
  have hPa : P a := ⟨disjoint_left.mp hWB ha, Or.inl (hWi a ha)⟩
  obtain ⟨C, _, hCmem, hPC, hconn, hclosed⟩ := ReachBlock.reach_block G P a hPa
  have hWC : W ⊆ C := by
    intro y hy
    exact (hCmem y).2 (hW a ha y hy)
  have hCB : Disjoint C B := by
    rw [disjoint_left]
    intro x hx
    exact (hPC x hx).1
  have hCU : Disjoint C U := by
    rw [disjoint_left]
    intro x hx hxU
    rcases (hPC x hx).2 with hfi | hfj
    · exact hsi ((hU x hxU).symm.trans hfi)
    · exact hsj ((hU x hxU).symm.trans hfj)
  have htwo : ∃ x ∈ C, ∃ y ∈ C, x ≠ y := by
    have herase : 0 < (W.erase a).card := by
      rw [card_erase_of_mem ha]
      omega
    obtain ⟨b, hb⟩ := card_pos.mp herase
    obtain ⟨hbne, hbW⟩ := mem_erase.mp hb
    exact ⟨a, hWC ha, b, hWC hbW, hbne.symm⟩
  have hcol : ∀ x ∈ C, f x = i ∨ f x = j := fun x hx => (hPC x hx).2
  have hext : ∀ x ∈ C, ∀ y ∉ B, y ∉ C → G.graph.Adj x y → f y ≠ i ∧ f y ≠ j := by
    intro x hx y hyB hyC hadj
    constructor
    · intro hfi
      exact hyC (hclosed x hx y hadj ⟨hyB, Or.inl hfi⟩)
    · intro hfj
      exact hyC (hclosed x hx y hadj ⟨hyB, Or.inr hfj⟩)
  exact ⟨C, hWC, hCB, hCU, hconn, htwo, hcol, hext⟩

end PaperFour.FixedContract

#print axioms PaperFour.FixedContract.fixed_contract
