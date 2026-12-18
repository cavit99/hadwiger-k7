import PaperFour.StarWithin
import PaperFour.BagModel

namespace PaperFour.StarModel
open C21 C21.Graph Finset
open scoped Classical
theorem star_model : ∀ (G : Graph) (n : ℕ) (B : Fin n → Finset (Fin G.n)) (S : Fin 7 → Finset (Fin n)) (r : Fin 7 → Fin n), (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i j, i ≠ j → Disjoint (S i) (S j)) → (∀ i, r i ∈ S i) → (∀ i, ∀ j ∈ S i, j ≠ r i → (∃ a ∈ B (r i), ∃ b ∈ B (j), G.graph.Adj a b)) → (∀ i j, i ≠ j → ∃ u ∈ S i, ∃ v ∈ S j, (∃ a ∈ B (u), ∃ b ∈ B (v), G.graph.Adj a b)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G n B S r hNonempty hWithin hB hS hr hStar hLink
  refine PaperFour.BagModel.bag_model G (fun i => (S i).biUnion B) ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨x, hx⟩ := hNonempty (r i)
    exact ⟨x, Finset.mem_biUnion.mpr ⟨r i, hr i, hx⟩⟩
  · intro i
    exact PaperFour.StarWithin.star_within G n B (S i) (r i)
      hNonempty hWithin (hr i) (hStar i)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hxi
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hxj
    have huv : u ≠ v := by
      intro heq
      rw [heq] at hu
      exact Finset.disjoint_left.mp (hS i j hij) hu hv
    exact Finset.disjoint_left.mp (hB u v huv) hxu hxv
  · intro i j hij
    obtain ⟨u, hu, v, hv, a, ha, b, hb, hab⟩ := hLink i j hij
    exact ⟨a, Finset.mem_biUnion.mpr ⟨u, hu, ha⟩,
      b, Finset.mem_biUnion.mpr ⟨v, hv, hb⟩, hab⟩

end PaperFour.StarModel

#print axioms PaperFour.StarModel.star_model
