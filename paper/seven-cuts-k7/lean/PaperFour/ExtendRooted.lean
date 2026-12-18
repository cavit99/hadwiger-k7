import PaperFour.RootSingletons

namespace PaperFour.ExtendRooted
open C21 C21.Graph Finset
open scoped Classical
theorem extend_rooted : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (R : Finset (Fin 7)) (X : Fin 7 → Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ i ∈ R, t i ∈ X i ∧ X i ⊆ A ∪ R.image t) → (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (X i) (X j)) → (∀ i ∈ R, (∀ x ∈ (X i), ∀ y ∈ (X i), Within G.graph (fun z => z ∈ (X i)) x y)) → (∀ i ∈ R, ∀ j ∈ R, i ≠ j → (∃ x ∈ (X i), ∃ y ∈ (X j), G.graph.Adj x y)) → let Z := fun i => if i ∈ R then X i else {t i}; (∀ i, t i ∈ Z i ∧ Z i ⊆ insert (t i) A) ∧ (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧ (∀ i, (∀ x ∈ (Z i), ∀ y ∈ (Z i), Within G.graph (fun z => z ∈ (Z i)) x y)) ∧ (∀ i j, i ≠ j → (G.graph.Adj (t i) (t j) ∨ (i ∈ R ∧ j ∈ R)) → (∃ x ∈ (Z i), ∃ y ∈ (Z j), G.graph.Adj x y)) := by
  intro G t A R X ht htA hX hDisj hConn hClique
  let Z : Fin 7 → Finset (Fin G.n) := fun i => if i ∈ R then X i else {t i}
  have hZ :
      (∀ i, t i ∈ Z i ∧ Z i ⊆ insert (t i) A) ∧
      (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) :=
    PaperFour.RootSingletons.root_singletons G t A R X ht htA hX hDisj
  have hZConn : ∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i,
      Within G.graph (fun z => z ∈ Z i) x y := by
    intro i
    by_cases hi : i ∈ R
    · simpa only [Z, if_pos hi] using hConn i hi
    · intro x hx y hy
      have hxt : x = t i := by
        simpa only [Z, if_neg hi, Finset.mem_singleton] using hx
      have hyt : y = t i := by
        simpa only [Z, if_neg hi, Finset.mem_singleton] using hy
      rw [hxt, hyt]
      exact .refl (hZ.1 i).1
  have hZAdj : ∀ i j, i ≠ j →
      (G.graph.Adj (t i) (t j) ∨ (i ∈ R ∧ j ∈ R)) →
      ∃ x ∈ Z i, ∃ y ∈ Z j, G.graph.Adj x y := by
    intro i j hij h
    rcases h with hEdge | ⟨hi, hj⟩
    · exact ⟨t i, (hZ.1 i).1, t j, (hZ.1 j).1, hEdge⟩
    · simpa only [Z, if_pos hi, if_pos hj] using hClique i hi j hj hij
  exact ⟨hZ.1, hZ.2, hZConn, hZAdj⟩

end PaperFour.ExtendRooted

#print axioms PaperFour.ExtendRooted.extend_rooted
