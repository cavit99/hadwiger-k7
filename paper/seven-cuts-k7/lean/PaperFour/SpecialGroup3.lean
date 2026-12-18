import PaperFour.RelabelRows3

namespace PaperFour.SpecialGroup3
open C21 C21.Graph Finset
open scoped Classical
theorem special_group_3 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ E ∈ [([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ ∃ M ∈ [([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)),([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => M.contains (x,y) || M.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j))) := by
  intro G T t ht hT E hE
  change (∀ i j : Fin 7, i ≠ j →
    ((E.contains (i,j) || E.contains (j,i)) = true ↔
      ¬ G.graph.Adj (t i) (t j))) → _
  intro hAdj
  first
  | have rows := @PaperFour.RelabelRows3.relabel_rows_3 G T t ht hT
  | have rows := @PaperFour.relabel_rows_3 G T t ht hT
  | have rows := @relabel_rows_3 G T t ht hT
  rcases List.mem_cons.mp hE with h | hE'
  · subst E
    obtain ⟨s, hs, hTs, hm⟩ := rows.1 hAdj
    exact ⟨s, hs, hTs,
      [(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      by decide, hm⟩
  rcases List.mem_cons.mp hE' with h | hE''
  · subst E
    obtain ⟨s, hs, hTs, hm⟩ := rows.2.1 hAdj
    exact ⟨s, hs, hTs,
      [(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)],
      by decide, hm⟩
  rcases List.mem_cons.mp hE'' with h | hE'''
  · subst E
    obtain ⟨s, hs, hTs, hm⟩ := rows.2.2.1 hAdj
    exact ⟨s, hs, hTs,
      [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      by decide, hm⟩
  rcases List.mem_cons.mp hE''' with h | hnil
  · subst E
    obtain ⟨s, hs, hTs, hm⟩ := rows.2.2.2 hAdj
    exact ⟨s, hs, hTs, [(2,3),(3,5),(5,6),(4,6),(2,4)], by decide, hm⟩
  · simp at hnil

end PaperFour.SpecialGroup3

#print axioms PaperFour.SpecialGroup3.special_group_3
