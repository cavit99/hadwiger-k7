import PaperFour.RelabelRows1

namespace PaperFour.SpecialGroup1
open C21 C21.Graph Finset
open scoped Classical
theorem special_group_1 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ E ∈ [([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ ∃ M ∈ [([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)),([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => M.contains (x,y) || M.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j))) := by
  intro G T t ht htT E hE
  dsimp only
  intro h
  rcases List.mem_cons.mp hE with he | hE
  on_goal 2 => rcases List.mem_cons.mp hE with he | hE
  on_goal 3 => rcases List.mem_cons.mp hE with he | hE
  on_goal 4 => rcases List.mem_cons.mp hE with he | hE
  on_goal 5 => simp at hE
  all_goals subst E
  on_goal 1 =>
    let M : List (Fin 7 × Fin 7) :=
      [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
    let p : Fin 7 → Fin 7 := ([2,3,4,5,0,1,6] : List (Fin 7)).get
  on_goal 2 =>
    let M : List (Fin 7 × Fin 7) :=
      [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]
    let p : Fin 7 → Fin 7 := ([5,3,4,2,0,1,6] : List (Fin 7)).get
  on_goal 3 =>
    let M : List (Fin 7 × Fin 7) :=
      [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
    let p : Fin 7 → Fin 7 := ([5,3,4,2,0,1,6] : List (Fin 7)).get
  on_goal 4 =>
    let M : List (Fin 7 × Fin 7) :=
      [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
    let p : Fin 7 → Fin 7 := ([5,3,4,2,0,1,6] : List (Fin 7)).get
  all_goals
    have hr : ∃ s : Fin 7 → Fin G.n,
        Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
        ∀ i j, i ≠ j →
          ((M.contains (i,j) || M.contains (j,i)) = true ↔
            ¬ G.graph.Adj (s i) (s j)) := by
      first
      | solve_by_elim [PaperFour.RelabelRows1.relabel_rows_1]
      | have hp : Function.Injective p := by
          change ∀ i j : Fin 7, p i = p j → i = j
          dsimp only [p]
          decide
        refine PaperFour.RelabelCut.relabel_cut G T t ht htT _ M p hp ?_ h
        dsimp only [M, p]
        decide
    obtain ⟨s, hs, hsT, hm⟩ := hr
    exact ⟨s, hs, hsT, M, by dsimp only [M]; decide, hm⟩

end PaperFour.SpecialGroup1

#print axioms PaperFour.SpecialGroup1.special_group_1
