import PaperFour

namespace PaperFour.RelabelCut
open C21 C21.Graph Finset
open scoped Classical
theorem relabel_cut : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → ∀ (E M : List (Fin 7 × Fin 7)) (p : Fin 7 → Fin 7), Function.Injective p → (∀ i j, (E.contains (i,j) || E.contains (j,i)) = (M.contains (p i,p j) || M.contains (p j,p i))) → (∀ i j, i ≠ j → ((E.contains (i,j) || E.contains (j,i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ (∀ i j, i ≠ j → ((M.contains (i,j) || M.contains (j,i)) = true ↔ ¬ G.graph.Adj (s i) (s j)))) := by
  intro G T t ht hT E M p hp hEM hE
  have hpSurj : Function.Surjective p := by
    first
    | exact Finite.surjective_of_injective p hp
    | exact Finite.surjective_of_injective hp
  let e : Fin 7 ≃ Fin 7 := Equiv.ofBijective p ⟨hp, hpSurj⟩
  have he (i : Fin 7) : p (e.symm i) = i := e.apply_symm_apply i
  refine ⟨fun i => t (e.symm i), ht.comp e.symm.injective, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hT x).mp hx
      refine ⟨e i, ?_⟩
      change t (e.symm (e i)) = x
      rw [e.symm_apply_apply, hi]
    · rintro ⟨i, hi⟩
      exact (hT x).mpr ⟨e.symm i, hi⟩
  · intro i j hij
    have hij' : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    have hm := hEM (e.symm i) (e.symm j)
    rw [he i, he j] at hm
    rw [← hm]
    exact hE (e.symm i) (e.symm j) hij'

end PaperFour.RelabelCut

#print axioms PaperFour.RelabelCut.relabel_cut
