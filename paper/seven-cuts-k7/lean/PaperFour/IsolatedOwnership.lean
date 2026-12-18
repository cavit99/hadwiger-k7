import PaperFour.SharedDouble

namespace PaperFour.IsolatedOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem isolated_ownership : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → ∀ x ∈ T, (∀ y ∈ T, ¬ L.Adj x y) → A x ∨ B x := by
  classical
  intro V T L A B hcard hdisj hA hB hadj x hx hiso
  have hxcard : x.card = 3 := hcard x hx
  have hle : 2 ≤ x.card := by omega
  have hdouble : ∃ q ⊆ x, q.card = 2 := by
    first
    | exact Finset.exists_subset_card_eq hle
    | exact exists_subset_cardinality_eq hle
    | have hnonempty : x.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hnonempty
      refine ⟨x.erase a, Finset.erase_subset _ _, ?_⟩
      rw [Finset.card_erase_of_mem ha, hxcard]
  obtain ⟨q, hqx, hqcard⟩ := hdouble
  have unique_extension (y : Finset V) (hy : y ∈ T) (hqy : q ⊆ y) : y = x := by
    by_contra hne
    have hxy : x ≠ y := fun heq => hne heq.symm
    have hinter : x ∩ y = q :=
      PaperFour.SharedDouble.shared_double V T x y q hcard hx hy hxy hqx hqy hqcard
    exact hiso y hy ((hadj x hx y hy).2 ⟨hxy, by rw [hinter, hqcard]⟩)
  rcases hA x hx q hqx hqcard with haq | ⟨y, hy, hqy, hay⟩
  · rcases hB x hx q hqx hqcard with hbq | ⟨y, hy, hqy, hby⟩
    · exact False.elim (hdisj q haq hbq)
    · rw [unique_extension y hy hqy] at hby
      exact Or.inr hby
  · rw [unique_extension y hy hqy] at hay
    exact Or.inl hay

end PaperFour.IsolatedOwnership

#print axioms PaperFour.IsolatedOwnership.isolated_ownership
