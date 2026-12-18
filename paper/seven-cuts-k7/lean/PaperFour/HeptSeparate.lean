import PaperFour.HeptUnion
import PaperFour.HeptHost0

namespace PaperFour.HeptSeparate
open C21 C21.Graph Finset
open scoped Classical
theorem hept_separate : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → split Z W → Disjoint (X ∪ Y) (Z ∪ W) → ((∃ a ∈ X, G.graph.Adj (t 2) a) ∧ (∃ a ∈ Y, G.graph.Adj (t 5) a)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y Z W ht hcycle
  dsimp only
  intro hXY hZW hdisj h25
  obtain ⟨hU, htouch⟩ := PaperFour.HeptUnion.hept_union G t Z W hZW
  obtain ⟨hXU, hYU⟩ := Finset.disjoint_union_left.mp hdisj
  rcases hXY with ⟨hX, hY, hXYdisj, hedge, hboth, _⟩
  have h0 := hboth 0 (by simp)
  have h1 := hboth 1 (by simp)
  have h4 := hboth 4 (by simp)
  exact PaperFour.HeptHost0.hept_host_0 G t X Y (Z ∪ W)
    ht hX hY hU hXYdisj hXU hYU hcycle hedge
    h0.1 h0.2 (htouch 0) h1.1 h1.2 (htouch 1)
    (htouch 2) (htouch 3) h4.1 h4.2 (htouch 4)
    (htouch 5) (htouch 6) h25.1 h25.2

end PaperFour.HeptSeparate

#print axioms PaperFour.HeptSeparate.hept_separate
