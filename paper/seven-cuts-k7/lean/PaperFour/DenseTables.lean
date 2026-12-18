import PaperFour.HostAlternatives
import PaperFour.BipCase
import PaperFour.PentCase
import PaperFour.SevenCycleRange

namespace PaperFour.DenseTables
open C21 C21.Graph Finset
open scoped Classical
private theorem dense_tables_append_right {α β : Type*}
    {L M : List α} {P Q R : β → Prop} {S : β → α → Prop}
    (h : ∃ t, P t ∧ Q t ∧ ∃ E ∈ M, S t E) :
    ∃ t, P t ∧ Q t ∧ (R t ∨ ∃ E ∈ L ++ M, S t E) := by
  obtain ⟨t, hp, hq, E, hE, hs⟩ := h
  exact ⟨t, hp, hq, Or.inr ⟨E, List.mem_append.mpr (Or.inr hE), hs⟩⟩

theorem dense_tables : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ a b c : Fin G.n, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) → (∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ ((∀ i j, G.graph.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) ∨ ∃ E ∈ (([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,1),(1,2),(2,3),(3,4),(0,4)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(1,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,5),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))])), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j)) := by
  intro G T hT htriangle hind
  rcases PaperFour.HostAlternatives.host_alternatives G T hT htriangle with
    hbip | hpent | hseven
  · obtain ⟨t, hinj, hrange, E, hE, hadj⟩ :=
      PaperFour.BipCase.bip_case G T hT hind hbip
    exact ⟨t, hinj, hrange, Or.inr ⟨E, List.mem_append.mpr (Or.inl hE), hadj⟩⟩
  · apply dense_tables_append_right
    have ⟨z, hzinj, hzT, hzadj⟩ := hpent
    first
    | solve_by_elim [PaperFour.PentCase.pent_case G T]
    | solve_by_elim [PaperFour.PentCase.pent_case]
    | exact?
  · obtain ⟨z, hzinj, hzT, hzadj⟩ := hseven
    refine ⟨z, hzinj, ?_, Or.inl hzadj⟩
    first
    | solve_by_elim [PaperFour.SevenCycleRange.seven_cycle_range]
    | have hsub : (Finset.univ.image z) ⊆ T := by
        intro x hx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        rw [← hi]
        exact hzT i
      have hcard : (Finset.univ.image z).card = T.card := by
        rw [Finset.card_image_of_injective _ hzinj, hT]
        simp
      have hEq : Finset.univ.image z = T :=
        Finset.eq_of_subset_of_card_le hsub hcard.ge
      intro x
      rw [← hEq]
      simp

end PaperFour.DenseTables

#print axioms PaperFour.DenseTables.dense_tables
