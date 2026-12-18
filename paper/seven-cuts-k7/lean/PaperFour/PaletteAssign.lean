import PaperFour

namespace PaperFour.PaletteAssign
open C21 C21.Graph Finset
open scoped Classical
theorem assign_spares : ∀ (G : Graph) (q : ℕ) (U : Finset (Fin G.n)) (I : Finset (Fin q)),
    U.card = I.card + 1 → ∃ (u : Fin q → Fin G.n) (w : Fin G.n),
    w ∈ U ∧ Set.InjOn u (↑I : Set (Fin q)) ∧ I.image u = U.erase w := by
  intro G q U I hcard
  have hpos : 0 < U.card := by
    rw [hcard]
    exact Nat.succ_pos _
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  have herase : (U.erase w).card = I.card :=
    (card_erase_of_mem hw).trans <| by
      rw [hcard]
      exact Nat.add_sub_cancel _ _
  have hFc : Fintype.card (↥I) = Fintype.card (↥(U.erase w)) := by
    rw [show Fintype.card (↥I) = I.card from Fintype.card_coe I]
    rw [show Fintype.card (↥(U.erase w)) = (U.erase w).card from Fintype.card_coe (U.erase w)]
    exact herase.symm
  let e := Fintype.equivOfCardEq hFc
  let u : Fin q → Fin G.n := fun i => if hi : i ∈ I then (e ⟨i, hi⟩).1 else w
  refine ⟨u, w, hw, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ I := mem_coe.mp ha
    have hb' : b ∈ I := mem_coe.mp hb
    have hua : u a = (e ⟨a, ha'⟩).1 := by
      dsimp [u]
      rw [dif_pos ha']
    have hub : u b = (e ⟨b, hb'⟩).1 := by
      dsimp [u]
      rw [dif_pos hb']
    have hab' : (e ⟨a, ha'⟩).1 = (e ⟨b, hb'⟩).1 := by
      rw [← hua, ← hub]
      exact hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab'))
  · apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases mem_image.mp hx with ⟨i, hi, hxi⟩
      have hui : u i = (e ⟨i, hi⟩).1 := by
        dsimp [u]
        rw [dif_pos hi]
      rw [← hxi, hui]
      exact (e ⟨i, hi⟩).2
    · intro hx
      let s : ↥(U.erase w) := ⟨x, hx⟩
      let i₀ : ↥I := e.symm s
      have hui : u i₀.1 = x := by
        dsimp [u]
        rw [if_pos i₀.2]
        exact congrArg Subtype.val (e.apply_symm_apply s)
      exact mem_image.mpr ⟨i₀.1, i₀.2, hui⟩

end PaperFour.PaletteAssign

#print axioms PaperFour.PaletteAssign.assign_spares
