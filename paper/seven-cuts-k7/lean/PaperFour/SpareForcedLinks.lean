import PaperFour.SpareOrdering
import PaperFour.SpareNonedges

namespace PaperFour.SpareForcedLinks
open C21 C21.Graph Finset
open scoped Classical
theorem spare_forced_links : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (r : Fin G.n), KConnected 7 G → (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → (X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) → ∀ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), (Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y.erase r ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∃ i, (∃ a ∈ (C i), G.graph.Adj r a)) → let linked := fun a b c d => ∃ X Y : Finset (Fin G.n), X ⊆ B ∪ G.boundary B ∧ Y ⊆ B ∪ G.boundary B ∧ Disjoint X Y ∧ X ∩ G.boundary B = {a,b} ∧ Y ∩ G.boundary B = {c,d} ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ a b c x y u v, [a,b,c,x,y,u,v].Nodup → ({a,b,c,x,y,u,v} : Finset (Fin G.n)) = G.boundary B → ¬ G.graph.Adj a b → ¬ G.graph.Adj x y → ¬ G.graph.Adj u v → ¬ G.graph.Adj x v → linked x y u v) → ∀ i j k : Fin 3, [i,j,k].Nodup → linked (x i) (y i) (x j) (y j) := by
  intro G T A B X Y r hK hAB hXY x y C hC
  dsimp only
  intro hlink i j k hijk
  obtain ⟨hnodup, hboundary⟩ :=
    PaperFour.SpareOrdering.spare_ordering G T A B X Y r hK hAB hXY x y C hC i j k hijk
  have hnon := PaperFour.SpareNonedges.spare_nonedges G T A B X Y r hK hAB hXY x y C hC
  exact hlink (x k) (y k) r (x i) (y i) (x j) (y j) hnodup hboundary
    (hnon k k) (hnon i i) (hnon j j) (hnon i j)

end PaperFour.SpareForcedLinks

#print axioms PaperFour.SpareForcedLinks.spare_forced_links
