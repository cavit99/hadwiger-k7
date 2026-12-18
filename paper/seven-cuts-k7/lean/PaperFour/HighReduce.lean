import PaperFour.Ramsey

namespace PaperFour.HighReduce
open C21 C21.Graph Finset
open scoped Classical
theorem delete_one : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z) →
    (∀ x ∈ T, 4 ≤ (T ∩ G.neighbours x).card) →
    ∃ R ⊆ T, R.card = 6 ∧ (∀ x ∈ R, 3 ≤ (R ∩ G.neighbours x).card) ∧
      ∃ A ⊆ R, A.card = 3 ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) := by
  intro G T hT hEdge hDeg
  have hpos : 0 < T.card := hT.symm ▸ Nat.succ_pos 6
  obtain ⟨t, ht⟩ := card_pos.mp hpos
  have hcard : (T.erase t).card = 6 := by
    simpa [hT] using card_erase_of_mem ht
  have hdeg : ∀ x ∈ T.erase t, 3 ≤ ((T.erase t) ∩ G.neighbours x).card := by
    intro x hx
    have hxT : x ∈ T := mem_of_mem_erase hx
    have hsub : T ∩ G.neighbours x ⊆ insert t ((T.erase t) ∩ G.neighbours x) := by
      intro y hy
      obtain ⟨hyT, hyN⟩ := mem_inter.mp hy
      cases eq_or_ne y t with
      | inl hyt => exact mem_insert.mpr (Or.inl hyt)
      | inr hyt =>
        exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨mem_erase.mpr ⟨hyt, hyT⟩, hyN⟩))
    exact Nat.le_of_succ_le_succ
      ((hDeg x hxT).trans ((card_le_card hsub).trans (card_insert_le t _)))
  exact ⟨T.erase t, erase_subset t T, hcard, hdeg,
    PaperFour.Ramsey.triangle_in_six G (T.erase t) hcard (fun x hx y hy z hz hxy hxz hyz =>
      hEdge x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) hxy hxz hyz)⟩

end PaperFour.HighReduce

#print axioms PaperFour.HighReduce.delete_one
