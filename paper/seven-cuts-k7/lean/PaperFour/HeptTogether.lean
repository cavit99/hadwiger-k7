import PaperFour.HeptUnion
import PaperFour.HeptHost1

namespace PaperFour.HeptTogether
open C21 C21.Graph Finset
open scoped Classical
theorem hept_together : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Z W → Disjoint (X ∪ Y) (Z ∪ W) → (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hcycle
  dsimp only
  intro hXY hZW hd hXextra
  obtain ⟨hX, hY, hdXY, hedge, hboth, _⟩ := hXY
  obtain ⟨hU, htouch⟩ := PaperFour.HeptUnion.hept_union G t Z W hZW
  have hdX : Disjoint X (Z ∪ W) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inl ha)) hb
  have hdY : Disjoint Y (Z ∪ W) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hd (Finset.mem_union.mpr (Or.inr ha)) hb
  exact PaperFour.HeptHost1.hept_host_1 G t X Y (Z ∪ W)
    ht hX hY hU hdXY hdX hdY hcycle hedge
    (hboth 0 (by simp)).1 (hboth 0 (by simp)).2 (htouch 0)
    (hboth 1 (by simp)).1 (hboth 1 (by simp)).2 (htouch 1)
    (htouch 2) (htouch 3)
    (hboth 4 (by simp)).1 (hboth 4 (by simp)).2 (htouch 4)
    (htouch 5) (htouch 6)
    (hXextra 2 (by simp)) (hXextra 3 (by simp))
    (hXextra 5 (by simp)) (hXextra 6 (by simp))

end PaperFour.HeptTogether

#print axioms PaperFour.HeptTogether.hept_together
