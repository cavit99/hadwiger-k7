import PaperFour.PaletteSpread
import PaperFour.PaletteFinish

namespace PaperFour.PaletteEnd
open C21 C21.Graph Finset
open scoped Classical
theorem spread_contradiction : ∀ (G : Graph) (q : ℕ) (A B U W : Finset (Fin G.n)) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (D : Fin q → Finset (Fin G.n)),
    Disjoint U B → U.card = I.card + 1 → s ∉ I → 3 ≤ I.card →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ x ∈ U, c x = s) →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Within G.graph (fun z => z ∉ B ∧ z ∉ D h) x y) →
    SevenColour.CriticalAt q G → G.Separated A B →
    (∀ x, x ∈ U ∪ W ↔ x ∉ A ∧ x ∉ B) →
    (∀ x ∈ W, c x ≠ s ∧ c x ∉ I) →
    ∀ g : Fin G.n → Fin q, (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) →
    Set.InjOn g (↑U : Set (Fin G.n)) → (∀ x ∈ U, ∀ y ∈ W, g x ≠ g y) →
    (∀ x ∈ W, ∀ y ∈ W, c x = c y ↔ g x = g y) → False := by
  intro G q A B U W c s I D hUB hcard hs h3 hc hUs hD hWithin hcrit hAB hcomp hW g hg hginj hcross hceq
  rcases PaletteSpread.spread G q B U c s I D hUB hcard hs h3 hc hUs hD hWithin with
    ⟨d, hdproper, hdinj, himage, hdkeep⟩
  refine PaletteFinish.palette_finish G q A B U W d g hcrit hAB hcomp hdproper hg hdinj hginj ?_ ?_
  · intro x hx y hy
    refine ⟨?_, hcross x hx y hy⟩
    intro hxy
    have hyeq : d y = c y := hdkeep y (hW y hy).1 (hW y hy).2
    have hmem : d y ∈ insert s I := hxy ▸ (himage ▸ Finset.mem_image_of_mem d hx)
    rcases Finset.mem_insert.mp hmem with hys | hyI
    · exact (hW y hy).1 (hyeq.symm.trans hys)
    · exact (hW y hy).2 (hyeq ▸ hyI)
  · intro x hx y hy
    rw [hdkeep x (hW x hx).1 (hW x hx).2, hdkeep y (hW y hy).1 (hW y hy).2]
    exact hceq x hx y hy

end PaperFour.PaletteEnd

#print axioms PaperFour.PaletteEnd.spread_contradiction
