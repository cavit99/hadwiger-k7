import PaperFour.RelabelRows2

namespace PaperFour.SpecialGroup2
open C21 C21.Graph Finset
open scoped Classical
theorem special_group_2 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ E ∈ [([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ ∃ M ∈ [([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)),([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => M.contains (x,y) || M.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j))) := by
  intro G T t ht hT E hE f hadj
  change ∀ i j : Fin 7, i ≠ j →
    ((E.contains (i,j) || E.contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j)) at hadj
  clear f
  let Relabeled (M : List (Fin 7 × Fin 7)) : Prop :=
    ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
      (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
      ∀ i j, i ≠ j →
        ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j))
  rcases List.mem_cons.mp hE with h | hE
  · subst E
    let M : List (Fin 7 × Fin 7) := [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]
    have hr : Relabeled M := by
      dsimp only [Relabeled]
      first
      | apply relabel_rows_2 <;> first | assumption | decide
      | apply PaperFour.RelabelRows2.relabel_rows_2 <;> first | assumption | decide
      | let p : Fin 7 → Fin 7 := fun i =>
          match i.val with
          | 0 => 0
          | 1 => 3
          | 2 => 4
          | 3 => 5
          | 4 => 1
          | 5 => 2
          | _ => 6
        refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ M p ?_ ?_ hadj
        · change ∀ i j : Fin 7, p i = p j → i = j
          dsimp only [p]
          decide
        · dsimp only [M, p]
          decide
    obtain ⟨s, hs, hTs, hm⟩ := hr
    exact ⟨s, hs, hTs, M, by dsimp only [M] <;> decide, hm⟩
  · rcases List.mem_cons.mp hE with h | hE
    · subst E
      let M : List (Fin 7 × Fin 7) := [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
      have hr : Relabeled M := by
        dsimp only [Relabeled]
        first
        | apply relabel_rows_2 <;> first | assumption | decide
        | apply PaperFour.RelabelRows2.relabel_rows_2 <;> first | assumption | decide
        | let p : Fin 7 → Fin 7 := fun i =>
            match i.val with
            | 0 => 5
            | 1 => 2
            | 2 => 3
            | 3 => 4
            | 4 => 0
            | 5 => 1
            | _ => 6
          refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ M p ?_ ?_ hadj
          · change ∀ i j : Fin 7, p i = p j → i = j
            dsimp only [p]
            decide
          · dsimp only [M, p]
            decide
      obtain ⟨s, hs, hTs, hm⟩ := hr
      exact ⟨s, hs, hTs, M, by dsimp only [M] <;> decide, hm⟩
    · rcases List.mem_cons.mp hE with h | hE
      · subst E
        let M : List (Fin 7 × Fin 7) := [(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
        have hr : Relabeled M := by
          dsimp only [Relabeled]
          first
          | apply relabel_rows_2 <;> first | assumption | decide
          | apply PaperFour.RelabelRows2.relabel_rows_2 <;> first | assumption | decide
          | let p : Fin 7 → Fin 7 := fun i =>
              match i.val with
              | 0 => 2
              | 1 => 6
              | 2 => 1
              | 3 => 0
              | 4 => 3
              | 5 => 4
              | _ => 5
            refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ M p ?_ ?_ hadj
            · change ∀ i j : Fin 7, p i = p j → i = j
              dsimp only [p]
              decide
            · dsimp only [M, p]
              decide
        obtain ⟨s, hs, hTs, hm⟩ := hr
        exact ⟨s, hs, hTs, M, by dsimp only [M] <;> decide, hm⟩
      · rcases List.mem_cons.mp hE with h | hnil
        · subst E
          let M : List (Fin 7 × Fin 7) := [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
          have hr : Relabeled M := by
            dsimp only [Relabeled]
            first
            | apply relabel_rows_2 <;> first | assumption | decide
            | apply PaperFour.RelabelRows2.relabel_rows_2 <;> first | assumption | decide
            | let p : Fin 7 → Fin 7 := fun i =>
                match i.val with
                | 0 => 4
                | 1 => 5
                | 2 => 3
                | 3 => 2
                | 4 => 0
                | 5 => 1
                | _ => 6
              refine PaperFour.RelabelCut.relabel_cut G T t ht hT _ M p ?_ ?_ hadj
              · change ∀ i j : Fin 7, p i = p j → i = j
                dsimp only [p]
                decide
              · dsimp only [M, p]
                decide
          obtain ⟨s, hs, hTs, hm⟩ := hr
          exact ⟨s, hs, hTs, M, by dsimp only [M] <;> decide, hm⟩
        · simp at hnil

end PaperFour.SpecialGroup2

#print axioms PaperFour.SpecialGroup2.special_group_2
