import PaperFour

namespace PaperFour.TriangleEdges
open C21 C21.Graph Finset
open scoped Classical
theorem triangle_edges : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (B : Fin 4 → Finset (Fin G.n)), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → (∀ i j, i ≠ j → (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b)) → (∀ i j, ∃ x ∈ B j, G.graph.Adj (t i) x) → let M := fun i : Fin 7 => if h : i.val < 3 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else B ⟨i.val - 3, by omega⟩; (∀ i j, i ≠ j → (∃ a ∈ (M i), ∃ b ∈ (M j), G.graph.Adj a b)) := by
  intro G t B ht hB hm
  dsimp only
  intro i j hij
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hi : i.val < 3
  · by_cases hj : j.val < 3
    · simp only [dite_eq_left hi, dite_eq_left hj, Finset.mem_singleton]
      have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by
        intro h
        have he : i.val = j.val := congrArg (fun x : Fin 3 => x.val) h
        exact hval he
      exact ⟨t ⟨i.val, hi⟩, rfl, t ⟨j.val, hj⟩, rfl, ht _ _ hne⟩
    · simp only [dite_eq_left hi, dite_eq_right hj, Finset.mem_singleton]
      obtain ⟨x, hx, hadj⟩ := hm ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      exact ⟨t ⟨i.val, hi⟩, rfl, x, hx, hadj⟩
  · by_cases hj : j.val < 3
    · simp only [dite_eq_right hi, dite_eq_left hj, Finset.mem_singleton]
      obtain ⟨x, hx, hadj⟩ := hm ⟨j.val, hj⟩ ⟨i.val - 3, by omega⟩
      exact ⟨x, hx, t ⟨j.val, hj⟩, rfl, hadj.symm⟩
    · simp only [dite_eq_right hi, dite_eq_right hj]
      have hne : (⟨i.val - 3, by omega⟩ : Fin 4) ≠ ⟨j.val - 3, by omega⟩ := by
        intro h
        have hs : i.val - 3 = j.val - 3 := congrArg (fun x : Fin 4 => x.val) h
        omega
      exact hB _ _ hne

end PaperFour.TriangleEdges

#print axioms PaperFour.TriangleEdges.triangle_edges
