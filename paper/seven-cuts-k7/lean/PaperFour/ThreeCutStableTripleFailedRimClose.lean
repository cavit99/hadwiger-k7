import PaperFour.FourPinRimQuotientFourPalette
import PaperFour.ThreeComponentStableTripleDiskGraft

namespace PaperFour.ThreeCutStableTripleFailedRimClose
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_stable_triple_failed_rim_close : ∀ (G : Graph) (C T U : Finset (Fin G.n)) (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)), SevenColour.CriticalAt 6 G → T.card = 7 → C.Nonempty → Disjoint C T → G.boundary C = T → (∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y) → U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → Function.Injective r → (univ : Finset (Fin 4)).image r = T \ U → (∀ i, H.Adj (r i) (r (i + 1))) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → H.Adj x y) → (∀ x ∈ C, ∀ i : Fin 4, G.graph.Adj x (r i) → H.Adj x (r i)) → (∀ (B : Finset (Fin 4)) (J : SimpleGraph (Sum (↥C) (↥B))), Nonempty (C21.Model J H) → ∃ k : Sum (↥C) (↥B) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) → False := by
  classical
  intro G C T U r H hCrit hT hC hDisj hBoundary hWithin hUT hU hIndep
    hr hImage hCycle hCC hCR hFour
  have hrC : ∀ i, r i ∉ C := by
    intro i hi
    have hPin : r i ∈ (univ : Finset (Fin 4)).image r :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hImage] at hPin
    exact Finset.disjoint_left.mp hDisj hi (Finset.mem_sdiff.mp hPin).1
  apply ThreeComponentStableTripleDiskGraft.three_component_stable_triple_disk_graft
    G C T U hCrit hT hC hDisj hBoundary hWithin hUT hU hIndep
  intro S K g hS hSCard hK hg _
  have hSubset : S ⊆ (univ : Finset (Fin 4)).image r := by
    rw [hImage]
    exact hS
  exact FourPinRimQuotientFourPalette.four_pin_rim_quotient_four_palette
    G C r H hr hrC hCycle hCC hCR hFour S K g hSubset hK hg (Or.inl hSCard)

end PaperFour.ThreeCutStableTripleFailedRimClose

#print axioms PaperFour.ThreeCutStableTripleFailedRimClose.three_cut_stable_triple_failed_rim_close
