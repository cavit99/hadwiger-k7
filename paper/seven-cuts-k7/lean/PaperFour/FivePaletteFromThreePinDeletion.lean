import PaperFour

namespace PaperFour.FivePaletteFromThreePinDeletion
open C21 C21.Graph Finset
open scoped Classical
theorem five_palette_from_three_pin_deletion : ∀ (G : Graph) (C W : Finset (Fin G.n)), Disjoint C W → W.card ≤ 4 → (∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ W → S.card ≤ 3 → K.card = 4 → (∀ x ∈ S, g x ∈ K) → (∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → g x ≠ g y) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ C, h x ∈ K) ∧ (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ C, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y)) → ∀ (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), K.card = 5 → (∀ x ∈ W, g x ∈ K) → (∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → g x ≠ g y) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ C, h x ∈ K) ∧ (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ C, ∀ y ∈ W, G.graph.Adj x y → h x ≠ g y) := by
  classical
  intro G C W _ hWcard extend K g hKcard hg hproper
  have hcolour : ∃ a ∈ K, W.Nonempty → ∃ w ∈ W, g w = a := by
    by_cases hW : W.Nonempty
    · obtain ⟨w, hw⟩ := hW
      exact ⟨g w, hg w hw, fun _ => ⟨w, hw, rfl⟩⟩
    · have hpos : 0 < K.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, ha, fun hw => (hW hw).elim⟩
  obtain ⟨a, ha, hoccupied⟩ := hcolour
  let S := W.filter (fun x => g x ≠ a)
  have hsub : S ⊆ W := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hScard : S.card ≤ 3 := by
    by_cases hW : W.Nonempty
    · obtain ⟨w, hw, hwa⟩ := hoccupied hW
      have hserase : S ⊆ W.erase w := by
        intro x hx
        obtain ⟨hxW, hxa⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨fun e => hxa (e ▸ hwa), hxW⟩
      have hle := Finset.card_le_card hserase
      rw [Finset.card_erase_of_mem hw] at hle
      omega
    · by_contra hlarge
      have hpos : 0 < S.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact hW ⟨x, hsub hx⟩
  have hsmall : (K.erase a).card = 4 := by
    rw [Finset.card_erase_of_mem ha, hKcard]
  have hpin : ∀ x ∈ S, g x ∈ K.erase a := by
    intro x hx
    obtain ⟨hxW, hxa⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨hxa, hg x hxW⟩
  obtain ⟨h, hh, hhproper, hhpin⟩ :=
    extend S (K.erase a) g hsub hScard hsmall hpin
      (fun x hx y hy e => hproper x (hsub hx) y (hsub hy) e)
  refine ⟨h, fun x hx => (Finset.mem_erase.mp (hh x hx)).2, hhproper, ?_⟩
  intro x hx y hy e
  by_cases hya : g y = a
  · rw [hya]
    exact (Finset.mem_erase.mp (hh x hx)).1
  · exact hhpin x hx y (Finset.mem_filter.mpr ⟨hy, hya⟩) e

end PaperFour.FivePaletteFromThreePinDeletion

#print axioms PaperFour.FivePaletteFromThreePinDeletion.five_palette_from_three_pin_deletion
