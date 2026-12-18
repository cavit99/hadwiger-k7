import PaperFour.IncidentOwnership
import PaperFour.IsolatedOwnership

namespace PaperFour.UnexposedOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem unexposed_ownership : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ q : Finset V, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) → let H := T.filter (fun x => ∃ y ∈ T, L.Adj x y ∧ ((A x ∧ ¬ A y) ∨ (B x ∧ ¬ B y))); H = ∅ → ∀ x ∈ T, A x ∨ B x := by
  classical
  intro V T L A B hthree hdis hA hB hL hcap
  dsimp only
  intro hH x hx
  by_cases hneighbour : ∃ y ∈ T, L.Adj x y
  · obtain ⟨y, hy, hxy⟩ := hneighbour
    have hnot : ¬ ((A y ∧ ¬ A x) ∨ (B y ∧ ¬ B x)) := by
      intro hdiff
      have hyH : y ∈ T.filter (fun u => ∃ v ∈ T, L.Adj u v ∧
          ((A u ∧ ¬ A v) ∨ (B u ∧ ¬ B v))) :=
        Finset.mem_filter.mpr ⟨hy, x, hx, hxy.symm, hdiff⟩
      rw [hH] at hyH
      simp at hyH
    rcases PaperFour.IncidentOwnership.incident_ownership
      V T L A B hthree hdis hA hB hL hcap x hx y hy hxy with
      hAx | hBx | hAy | hBy
    · exact Or.inl hAx
    · exact Or.inr hBx
    · left
      by_contra hnAx
      exact hnot (Or.inl ⟨hAy, hnAx⟩)
    · right
      by_contra hnBx
      exact hnot (Or.inr ⟨hBy, hnBx⟩)
  · exact PaperFour.IsolatedOwnership.isolated_ownership
      V T L A B hthree hdis hA hB hL x hx
      (fun y hy hxy => hneighbour ⟨y, hy, hxy⟩)

end PaperFour.UnexposedOwnership

#print axioms PaperFour.UnexposedOwnership.unexposed_ownership
