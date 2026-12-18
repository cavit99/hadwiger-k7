import PaperFour

namespace PaperFour.ShoreOrder
open C21 C21.Graph Finset
open scoped Classical
theorem shore_order : ∀ (G : Graph) (R C : Finset (Fin G.n)) (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n), Disjoint R C → Function.Injective r → Function.Injective c → (∀ x, x ∈ R ↔ ∃ i, r i = x) → (∀ x, x ∈ C ↔ ∃ i, c i = x) → (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) → (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y) → ∀ (p : Fin 3 ≃ Fin 3) (q : Fin 4 ≃ Fin 4), ∀ t : Fin 7 → Fin G.n, ((∀ j : Fin 4, t (Fin.castAdd 3 j) = c (q.symm j)) ∧ (∀ i : Fin 3, t (Fin.natAdd 4 i) = r (p i))) → let N := fun i => univ.filter (fun j => G.graph.Adj (r i) (c j)); (∀ i j : Fin 4, ¬ G.graph.Adj (t (Fin.castAdd 3 i)) (t (Fin.castAdd 3 j))) ∧ (∀ i j : Fin 3, ¬ G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.natAdd 4 j))) ∧ (∀ i : Fin 3, ∀ j : Fin 4, G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.castAdd 3 j)) ↔ j ∈ (N (p i)).image q) := by
  classical
  intro G R C r c _ _ _ hR hC hRR hCC p q t ht
  have hrMem (i : Fin 3) : r i ∈ R := (hR (r i)).2 ⟨i, rfl⟩
  have hcMem (j : Fin 4) : c j ∈ C := (hC (c j)).2 ⟨j, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [ht.1 i, ht.1 j]
    exact hCC _ (hcMem (q.symm i)) _ (hcMem (q.symm j))
  · intro i j
    rw [ht.2 i, ht.2 j]
    exact hRR _ (hrMem (p i)) _ (hrMem (p j))
  · intro i j
    rw [ht.2 i, ht.1 j]
    constructor
    · intro h
      exact Finset.mem_image.mpr
        ⟨q.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, q.apply_symm_apply j⟩
    · intro h
      obtain ⟨k, hk, hq⟩ := Finset.mem_image.mp h
      have he : k = q.symm j :=
        q.injective (hq.trans (q.apply_symm_apply j).symm)
      rw [← he]
      exact (Finset.mem_filter.mp hk).2

end PaperFour.ShoreOrder

#print axioms PaperFour.ShoreOrder.shore_order
