import PaperFour.RelabelRows6

namespace PaperFour.SpecialGroup6
open C21 C21.Graph Finset
open scoped Classical
theorem special_group_6 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ E ∈ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ ∃ M ∈ [([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)),([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => M.contains (x,y) || M.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j))) := by
  intro G T t ht hT E hE f h
  have transfer (L M : List (Fin 7 × Fin 7)) (p : Fin 7 → Fin 7)
      (hL : ∀ i j : Fin 7, i ≠ j →
        ((L.contains (i,j) || L.contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j)))
      (hp : ∀ i j : Fin 7, p i = p j → i = j)
      (he : ∀ i j : Fin 7, (L.contains (i,j) || L.contains (j,i)) =
        (M.contains (p i,p j) || M.contains (p j,p i))) :
      ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
        (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
        ∀ i j : Fin 7, i ≠ j →
          ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)) :=
    PaperFour.RelabelCut.relabel_cut G T t ht hT L M p (fun {_ _} e => hp _ _ e) he hL
  rcases List.mem_cons.mp hE with he | hE
  · subst E
    let M : List (Fin 7 × Fin 7) :=
      [(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
    have hr : ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
        (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
        ∀ i j : Fin 7, i ≠ j →
          ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)) := by
      first
      | apply PaperFour.RelabelRows6.relabel_rows_6 <;> first | assumption | decide
      | apply relabel_rows_6 <;> first | assumption | decide
      | exact transfer _ M (fun i => match i.val with
          | 0 => 4
          | 1 => 6
          | 2 => 3
          | 3 => 1
          | 4 => 0
          | 5 => 2
          | _ => 5) h (by decide) (by decide)
    obtain ⟨s, hs, hTs, hm⟩ := hr
    exact ⟨s, hs, hTs, M, by dsimp only [M]; decide, hm⟩
  · rcases List.mem_cons.mp hE with he | hE
    · subst E
      let M : List (Fin 7 × Fin 7) :=
        [(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
      have hr : ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
          (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
          ∀ i j : Fin 7, i ≠ j →
            ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)) := by
        first
        | apply PaperFour.RelabelRows6.relabel_rows_6 <;> first | assumption | decide
        | apply relabel_rows_6 <;> first | assumption | decide
        | exact transfer _ M (fun i => match i.val with
            | 0 => 4
            | 1 => 2
            | 2 => 0
            | 3 => 3
            | 4 => 6
            | 5 => 1
            | _ => 5) h (by decide) (by decide)
      obtain ⟨s, hs, hTs, hm⟩ := hr
      exact ⟨s, hs, hTs, M, by dsimp only [M]; decide, hm⟩
    · rcases List.mem_cons.mp hE with he | hE
      · subst E
        let M : List (Fin 7 × Fin 7) :=
          [(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)]
        have hr : ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
            (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
            ∀ i j : Fin 7, i ≠ j →
              ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)) := by
          first
          | apply PaperFour.RelabelRows6.relabel_rows_6 <;> first | assumption | decide
          | apply relabel_rows_6 <;> first | assumption | decide
          | exact transfer _ M (fun i => match i.val with
              | 0 => 1
              | 1 => 3
              | 2 => 6
              | 3 => 2
              | 4 => 0
              | 5 => 4
              | _ => 5) h (by decide) (by decide)
        obtain ⟨s, hs, hTs, hm⟩ := hr
        exact ⟨s, hs, hTs, M, by dsimp only [M]; decide, hm⟩
      · rcases List.mem_cons.mp hE with he | hempty
        · subst E
          let M : List (Fin 7 × Fin 7) :=
            [(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
          have hr : ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
              (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
              ∀ i j : Fin 7, i ≠ j →
                ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)) := by
            first
            | apply PaperFour.RelabelRows6.relabel_rows_6 <;> first | assumption | decide
            | apply relabel_rows_6 <;> first | assumption | decide
            | exact transfer _ M (fun i => match i.val with
                | 0 => 4
                | 1 => 6
                | 2 => 5
                | 3 => 1
                | 4 => 0
                | 5 => 2
                | _ => 3) h (by decide) (by decide)
          obtain ⟨s, hs, hTs, hm⟩ := hr
          exact ⟨s, hs, hTs, M, by dsimp only [M]; decide, hm⟩
        · cases hempty

end PaperFour.SpecialGroup6

#print axioms PaperFour.SpecialGroup6.special_group_6
