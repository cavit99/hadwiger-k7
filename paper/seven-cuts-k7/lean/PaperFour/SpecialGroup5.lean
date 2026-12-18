import PaperFour.RelabelRows5

namespace PaperFour.SpecialGroup5
open C21 C21.Graph Finset
open scoped Classical
theorem special_group_5 : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ E ∈ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ ∃ M ∈ [([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)),([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => M.contains (x,y) || M.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j))) := by
  intro G T t ht hT E hE
  dsimp only
  intro hf
  rcases List.mem_cons.mp hE with he | hE
  let M : List (Fin 7 × Fin 7) := [(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)]
  let p : Fin 7 → Fin 7 := fun i =>
    if i = 0 then 5 else if i = 1 then 6 else if i = 2 then 3 else
    if i = 3 then 0 else if i = 4 then 2 else if i = 5 then 1 else 4
  rotate_left
  rcases List.mem_cons.mp hE with he | hE
  let M : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  let p : Fin 7 → Fin 7 := fun i =>
    if i = 0 then 6 else if i = 1 then 4 else if i = 2 then 0 else
    if i = 3 then 1 else if i = 4 then 5 else if i = 5 then 3 else 2
  rotate_left
  rcases List.mem_cons.mp hE with he | hE
  let M : List (Fin 7 × Fin 7) := [(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  let p : Fin 7 → Fin 7 := fun i =>
    if i = 0 then 5 else if i = 1 then 6 else if i = 2 then 3 else
    if i = 3 then 0 else if i = 4 then 1 else if i = 5 then 2 else 4
  rotate_left
  rcases List.mem_cons.mp hE with he | hE
  let M : List (Fin 7 × Fin 7) := [(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)]
  let p : Fin 7 → Fin 7 := fun i =>
    if i = 0 then 2 else if i = 1 then 5 else if i = 2 then 6 else
    if i = 3 then 3 else if i = 4 then 0 else if i = 5 then 1 else 4
  rotate_left
  simp at hE
  all_goals
    have hp : Function.Injective p := by
      change ∀ i j : Fin 7, p i = p j → i = j
      dsimp only [p]
      first
      | decide
      | intro i j
        fin_cases i <;> fin_cases j <;> decide
    have hpres : ∀ i j : Fin 7,
        (E.contains (i,j) || E.contains (j,i)) =
          (M.contains (p i,p j) || M.contains (p j,p i)) := by
      rw [he]
      dsimp only [M, p]
      first
      | decide
      | intro i j
        fin_cases i <;> fin_cases j <;> decide
    have hr : ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
        (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
        ∀ i j, i ≠ j →
          ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)) := by
      first
      | exact relabel_rows_5 G T t ht hT E M p hp hpres hf
      | rw [he] at hf hpres
        apply relabel_rows_5 <;> assumption
      | exact PaperFour.RelabelCut.relabel_cut G T t ht hT E M p hp hpres hf
    obtain ⟨s, hs, hsT, hm⟩ := hr
    refine ⟨s, hs, hsT, M, ?_, hm⟩
    dsimp only [M]
    decide

end PaperFour.SpecialGroup5

#print axioms PaperFour.SpecialGroup5.special_group_5
