import PaperFour

namespace PaperFour.PentagonOrder
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_order : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n) (z : Fin 5 → Fin G.n), (∀ i j : Fin 5, G.graph.Adj (z i) (z j) ↔ (i + 1 = j ∨ j + 1 = i)) → ∀ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) → ∀ t : Fin 7 → Fin G.n, ((∀ i : Fin 5, t (Fin.castAdd 2 i) = z (p.symm i)) ∧ t 5 = u ∧ t 6 = v) → let A := univ.filter (fun i => G.graph.Adj u (z i)); let B := univ.filter (fun i => G.graph.Adj v (z i)); let e : Bool := decide (G.graph.Adj u v); (∀ i j : Fin 5, G.graph.Adj (t (Fin.castAdd 2 i)) (t (Fin.castAdd 2 j)) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ (∀ i : Fin 5, (G.graph.Adj (t 5) (t (Fin.castAdd 2 i)) ↔ i ∈ A.image p) ∧ (G.graph.Adj (t 6) (t (Fin.castAdd 2 i)) ↔ i ∈ B.image p)) ∧ (G.graph.Adj (t 5) (t 6) ↔ e = true) := by
  intro G T u v z hz p hp t ht
  rcases ht with ⟨htz, htu, htv⟩
  have himage (w : Fin G.n) (i : Fin 5) :
      G.graph.Adj w (z (p.symm i)) ↔
        i ∈ (univ.filter (fun j => G.graph.Adj w (z j))).image p := by
    rw [Finset.mem_image]
    constructor
    · intro h
      exact ⟨p.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        p.apply_symm_apply i⟩
    · rintro ⟨j, hj, hji⟩
      have he : j = p.symm i :=
        p.injective (hji.trans (p.apply_symm_apply i).symm)
      rw [← he]
      exact (Finset.mem_filter.mp hj).2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [htz i, htz j, hz]
    simpa only [Equiv.apply_symm_apply] using (hp (p.symm i) (p.symm j))
  · intro i
    rw [htu, htv, htz i]
    exact ⟨himage u i, himage v i⟩
  · simp [htu, htv]

end PaperFour.PentagonOrder

#print axioms PaperFour.PentagonOrder.pentagon_order
