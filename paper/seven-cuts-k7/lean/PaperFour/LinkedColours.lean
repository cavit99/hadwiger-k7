import PaperFour.DiskLinkage

namespace PaperFour.LinkedColours
open C21 C21.Graph Finset
open scoped Classical
theorem linked_colours : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (a b c d : Fin G.n),
    G.Critical → Disjoint A B → X ⊆ A ∪ T → Y ⊆ A ∪ T → Disjoint A T → Disjoint X Y →
    X ∩ T = {a,b} → Y ∩ T = {c,d} → a ≠ b →
    ¬ G.graph.Adj a b → ¬ G.graph.Adj c d →
    (G.graph.induce (↑X : Set (Fin G.n))).Connected →
    (G.graph.induce (↑Y : Set (Fin G.n))).Connected →
    ∃ f : Fin G.n → Fin 6, (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ f a = f b ∧ f c = f d := by
  intro G T A B X Y a b c d hCrit hAB hX hY hAT hXY hXT hYT hab hnab hncd hXc hYc
  obtain ⟨f, hf, hfab, hfcd⟩ :=
    DiskLinkage.two_path_contraction G T A X Y a b c d hCrit hX hY hAT hXY hXT hYT hab hnab hncd hXc hYc
  have hout : ∀ v ∈ B ∪ T, v ∉ A := by
    intro v hv hvA
    exact (disjoint_left.mp (disjoint_union_right.mpr ⟨hAB, hAT⟩) hvA) hv
  exact ⟨f, fun x hx y hy hadj => hf x (hout x hx) y (hout y hy) hadj, hfab, hfcd⟩

end PaperFour.LinkedColours

#print axioms PaperFour.LinkedColours.linked_colours
