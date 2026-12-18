import PaperFour.TripleDominate

namespace PaperFour.StableImage
open C21 C21.Graph Finset
open scoped Classical
theorem dominating_image : ∀ (G : Graph) (T U C : Finset (Fin G.n)) (f : Fin G.n → Fin 6) (i : Fin 6),
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
    U ⊆ C → (∀ x ∈ C, f x = i) →
    (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → f x ≠ f y) →
    ∀ y ∈ T \ C, f y ≠ i := by
  intro G T U C f i hindep hUT hUcard hUindep hUC hcol hcross y hy hfi
  have hyT : y ∈ T := (mem_sdiff.mp hy).1
  have hyC : y ∉ C := (mem_sdiff.mp hy).2
  have hyU : y ∉ U := fun h => hyC (hUC h)
  obtain ⟨x, hxU, hadj⟩ :=
    PaperFour.TripleDominate.triple_dominates G T hindep U hUT hUcard hUindep y
      (mem_sdiff.mpr ⟨hyT, hyU⟩)
  exact hcross x (hUC hxU) y hyC hadj.symm ((hcol x (hUC hxU)).trans hfi.symm)

end PaperFour.StableImage

#print axioms PaperFour.StableImage.dominating_image
