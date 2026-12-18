import PaperFour.SideSpare
import PaperFour.PaletteAssign

namespace PaperFour.PaletteSpread
open C21 C21.Graph Finset
open scoped Classical
theorem spread_classes : ∀ (G : Graph) (q : ℕ) (B U : Finset (Fin G.n)) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (D : Fin q → Finset (Fin G.n)),
    Disjoint U B → U.card = I.card + 1 → s ∉ I → 3 ≤ I.card →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ x ∈ U, c x = s) →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Within G.graph (fun z => z ∉ B ∧ z ∉ D h) x y) →
    ∃ d : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      Set.InjOn d (↑U : Set (Fin G.n)) ∧ U.image d = insert s I ∧
      (∀ r, r ≠ s → r ∉ I → ∀ x, d x = r ↔ c x = r) ∧
      ∀ x, c x ≠ s → c x ∉ I → d x = c x := by
  intro G q B U c s I D hUB hcard hsI hI hcol hUs hD hsep
  obtain ⟨u, w, hwU, hinj, himg⟩ := PaperFour.PaletteAssign.assign_spares G q U I hcard
  have huiU : ∀ i ∈ I, u i ∈ U := by
    intro i hi
    apply Finset.mem_of_mem_erase
    rw [← himg]
    exact Finset.mem_image_of_mem u hi
  have huiB : ∀ i ∈ I, u i ∉ B := by
    intro i hi
    exact Finset.disjoint_left.mp hUB (huiU i hi)
  have hwB : w ∉ B := Finset.disjoint_left.mp hUB hwU
  have hcu : ∀ i ∈ I, c (u i) = s := by
    intro i hi
    exact hUs (u i) (huiU i hi)
  have hcw : c w = s := hUs w hwU
  have hdist : ∀ i ∈ I, u i ≠ w := by
    intro i hi
    apply Finset.ne_of_mem_erase
    rw [← himg]
    exact Finset.mem_image_of_mem u hi
  have hsepIJ : ∀ h ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ Within G.graph (fun x => x ∉ B ∧ x ∉ D h) (u i) (u j) := by
    intro h hh i hi j hj hij
    have hne : u i ≠ u j := by
      intro heq
      exact hij (hinj hi hj heq)
    exact hsep h hh (u i) (huiU i hi) (u j) (huiU j hj) hne
  have hsepW : ∀ h ∈ I, ∀ i ∈ I,
      ¬ Within G.graph (fun x => x ∉ B ∧ x ∉ D h) (u i) w := by
    intro h hh i hi
    exact hsep h hh (u i) (huiU i hi) w hwU (hdist i hi)
  obtain ⟨d, hdAdj, hdU, hdw, hdFix⟩ :=
    PaperFour.SideSpare.side_third_spare_classes G B q c s I u w D huiB hwB hcol hsI hI hcu hcw hD
      hsepIJ hsepW
  have hsub : insert s I ⊆ U.image d := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with ha | haI
    · rw [ha]
      exact Finset.mem_image.mpr ⟨w, hwU, hdw⟩
    · exact Finset.mem_image.mpr ⟨u a, huiU a haI, hdU a haI⟩
  have hcd : (insert s I).card = U.card := by
    rw [Finset.card_insert_of_notMem hsI, hcard]
  have hle : (U.image d).card ≤ (insert s I).card := by
    rw [hcd]
    exact Finset.card_image_le
  have himgd : U.image d = insert s I := (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hinjd : Set.InjOn d (↑U : Set (Fin G.n)) := by
    apply Finset.card_image_iff.mp
    rw [himgd, hcd]
  exact ⟨d, hdAdj, hinjd, himgd, hdFix⟩

theorem spread : ∀ (G : Graph) (q : ℕ) (B U : Finset (Fin G.n)) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (D : Fin q → Finset (Fin G.n)),
    Disjoint U B → U.card = I.card + 1 → s ∉ I → 3 ≤ I.card →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ x ∈ U, c x = s) →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Within G.graph (fun z => z ∉ B ∧ z ∉ D h) x y) →
    ∃ d : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      Set.InjOn d (↑U : Set (Fin G.n)) ∧ U.image d = insert s I ∧
      ∀ x, c x ≠ s → c x ∉ I → d x = c x := by
  intro G q B U c s I D hUB hcard hsI hI hcol hUs hD hsep
  obtain ⟨d, ha, hb, hc1, _, hd⟩ := spread_classes G q B U c s I D hUB hcard hsI hI hcol hUs hD hsep
  exact ⟨d, ha, hb, hc1, hd⟩

end PaperFour.PaletteSpread

#print axioms PaperFour.PaletteSpread.spread

#print axioms PaperFour.PaletteSpread.spread_classes
