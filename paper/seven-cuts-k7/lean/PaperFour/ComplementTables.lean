import PaperFour.MaskedComplement
import PaperFour.MaskedBounds
import PaperFour.DenseTables

namespace PaperFour.ComplementTables
open C21 C21.Graph Finset
open scoped Classical
private theorem transfer_complement_table
    (G : Graph) (T : Finset (Fin G.n)) (F : SimpleGraph (Fin G.n))
    (hF : ∀ x y, F.Adj x y ↔ x ∈ T ∧ y ∈ T ∧ G.graphᶜ.Adj x y)
    (tables : List (List (Fin 7 × Fin 7)))
    (h : ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧
      (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧
      ((∀ i j, F.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) ∨
        ∃ E ∈ tables,
          let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true
          ∀ i j : Fin 7, f i j ↔ F.Adj (t i) (t j))) :
    ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧
      (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧
      ((∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) ∨
        ∃ E ∈ tables,
          let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true
          ∀ i j : Fin 7, f i j ↔ G.graphᶜ.Adj (t i) (t j)) := by
  obtain ⟨t, ht, hr, hc⟩ := h
  have hm (i : Fin 7) : t i ∈ T := (hr (t i)).2 ⟨i, rfl⟩
  have hadj (i j : Fin 7) : F.Adj (t i) (t j) ↔ G.graphᶜ.Adj (t i) (t j) := by
    constructor
    · intro e
      exact ((hF (t i) (t j)).1 e).2.2
    · intro e
      exact (hF (t i) (t j)).2 ⟨hm i, hm j, e⟩
  refine ⟨t, ht, hr, ?_⟩
  rcases hc with hcycle | ⟨E, hE, htable⟩
  · exact Or.inl (fun i j => (hadj i j).symm.trans (hcycle i j))
  · exact Or.inr ⟨E, hE, fun i j => (htable i j).trans (hadj i j)⟩
theorem complement_tables : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, G.graphᶜ.Adj a b → G.graphᶜ.Adj b c → ¬ G.graphᶜ.Adj c a) → (∀ I ⊆ T, G.graphᶜ.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 4) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ ((∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) ∨ ∃ E ∈ (([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))])), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graphᶜ.Adj (t i) (t j)) := by
  intro G T hT htri hind
  classical
  obtain ⟨F, hF⟩ := PaperFour.MaskedComplement.masked_complement G T
  obtain ⟨htriangle, hindependent⟩ :=
    PaperFour.MaskedBounds.masked_bounds G T htri hind F hF
  let H : Graph := ⟨G.n, F⟩
  refine transfer_complement_table G T F hF _ ?_
  change ∃ t : Fin 7 → Fin H.n, Function.Injective t ∧
    (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧
    ((∀ i j, H.graph.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) ∨
      ∃ E : List (Fin 7 × Fin 7), E ∈ (_ : List (List (Fin 7 × Fin 7))) ∧
        (let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true
         ∀ i j : Fin 7, f i j ↔ H.graph.Adj (t i) (t j)))
  have htriangleOn : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
      H.graph.Adj a b → H.graph.Adj b c → ¬ H.graph.Adj c a :=
    fun a _ b _ c _ => htriangle a b c
  first
  | exact PaperFour.DenseTables.dense_tables H T hT htriangle hindependent
  | exact PaperFour.DenseTables.dense_tables H T hT htriangleOn hindependent
  | solve
    | apply PaperFour.DenseTables.dense_tables H T <;> assumption
    | apply PaperFour.DenseTables.dense_tables H <;> assumption
  | exact?

end PaperFour.ComplementTables

#print axioms PaperFour.ComplementTables.complement_tables
