import PaperFour.RootUnion

namespace PaperFour.TwoCompletions
open C21 C21.Graph Finset
open scoped Classical
theorem completion_cross_disjoint
    {n : ℕ} (t : Fin 7 → Fin n) (X Y : Fin 7 → Finset (Fin n))
    (A B : Finset (Fin n)) (ht : Function.Injective t) (hAB : Disjoint A B)
    (htAB : ∀ i, t i ∉ A ∧ t i ∉ B)
    (hloc : ∀ i, X i ⊆ insert (t i) A ∧ Y i ⊆ insert (t i) B) :
    ∀ i j, i ≠ j → Disjoint (X i) (Y j) := by
  intro i j hij
  simp only [Finset.disjoint_left] at hAB ⊢
  intro x hx hxY
  have hxi : x = t i ∨ x ∈ A := Finset.mem_insert.mp ((hloc i).1 hx)
  have hyj : x = t j ∨ x ∈ B := Finset.mem_insert.mp ((hloc j).2 hxY)
  cases hxi with
  | inl hxi =>
    cases hyj with
    | inl hyj => exact hij (ht (hxi.symm.trans hyj))
    | inr hxB =>
      rw [hxi] at hxB
      exact (htAB i).2 hxB
  | inr hxA =>
    cases hyj with
    | inl hyj =>
      rw [hyj] at hxA
      exact (htAB j).1 hxA
    | inr hxB => exact hAB hxA hxB

theorem two_completions : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Fin 7 → Finset (Fin G.n)), Function.Injective t →
∀ (A B : Finset (Fin G.n)), Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ i, X i ⊆ insert (t i) A ∧ Y i ⊆ insert (t i) B) →
(∀ i, t i ∈ X i ∧ t i ∈ Y i) →
(∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) →
(∀ i, (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y)) →
(∀ i j, i ≠ j → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y) ∨ (∃ x ∈ Y i, ∃ y ∈ Y j, G.graph.Adj x y)) →
C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y ht A B hAB htAB hloc hmem hXX hconn hedge
  exact PaperFour.RootUnion.union_minor G t X Y ht hmem hXX
    (completion_cross_disjoint t X Y A B ht hAB htAB hloc) hconn hedge

end PaperFour.TwoCompletions

#print axioms PaperFour.TwoCompletions.two_completions
