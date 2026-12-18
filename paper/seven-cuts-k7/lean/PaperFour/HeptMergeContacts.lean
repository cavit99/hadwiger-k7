import PaperFour

namespace PaperFour.HeptMergeContacts
open C21 C21.Graph Finset
open scoped Classical
theorem hept_merge_contacts : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B W : Finset (Fin G.n)) (P Q : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let side := fun (A : Finset (Fin G.n)) (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)) => (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ (t i ∈ W → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ A ∧ Y ⊆ A ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ W → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); side A P X Y → side B Q Z R → let M := fun i => P i ∪ Q i; (∀ i, t i ∈ W ↔ i ∈ ([2,3,5,6] : List (Fin 7))) → let pair := fun X Y : Finset (Fin G.n) => (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); pair X Y ∧ pair Z R := by
  intro G t A B W P Q X Y Z R _ _ _ side hP hQ M hW pair
  have outside : ∀ i ∈ ([0,1,4] : List (Fin 7)), t i ∉ W := by
    intro i hi hw
    have hj := (hW i).mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h <;> rw [h] at hj <;>
      exact (by decide : ¬ _ ) hj
  have build (N : Fin 7 → Finset (Fin G.n)) (U V : Finset (Fin G.n))
      (hsub : ∀ i, N i ⊆ M i)
      (hedge : ∃ a ∈ U, ∃ b ∈ V, G.graph.Adj a b)
      (hany : ∀ i, (∃ a ∈ N i, ∃ b ∈ U, G.graph.Adj a b) ∨
        (∃ a ∈ N i, ∃ b ∈ V, G.graph.Adj a b))
      (hboth : ∀ i, t i ∉ W → (∃ a ∈ N i, ∃ b ∈ U, G.graph.Adj a b) ∧
        (∃ a ∈ N i, ∃ b ∈ V, G.graph.Adj a b)) : pair U V := by
    have liftContact (i : Fin 7) (S : Finset (Fin G.n)) :
        (∃ a ∈ N i, ∃ b ∈ S, G.graph.Adj a b) →
        (∃ a ∈ M i, ∃ b ∈ S, G.graph.Adj a b) := by
      rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨a, hsub i ha, b, hb, hab⟩
    refine ⟨hedge, ?_, ?_⟩
    · intro i hi
      obtain ⟨hu, hv⟩ := hboth i (outside i hi)
      exact ⟨liftContact i U hu, liftContact i V hv⟩
    · intro i _
      exact (hany i).elim (fun hu => Or.inl (liftContact i U hu))
        (fun hv => Or.inr (liftContact i V hv))
  dsimp only [side] at hP hQ
  rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, hXY, _, hPany, hPboth⟩
  rcases hQ with ⟨_, _, _, _, _, _, _, _, _, _, hZR, _, hQany, hQboth⟩
  exact ⟨build P X Y (fun i _ ha => Finset.mem_union.mpr (Or.inl ha))
      hXY hPany hPboth,
    build Q Z R (fun i _ ha => Finset.mem_union.mpr (Or.inr ha))
      hZR hQany hQboth⟩

end PaperFour.HeptMergeContacts

#print axioms PaperFour.HeptMergeContacts.hept_merge_contacts
