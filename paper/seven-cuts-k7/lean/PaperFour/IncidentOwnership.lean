import PaperFour.SharedDouble

namespace PaperFour.IncidentOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem incident_ownership : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ q : Finset V, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) → ∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x ∨ B x ∨ A y ∨ B y := by
  classical
  intro V T L A B _ hdis hA hB hAdj hcap x hx y hy hxy
  obtain ⟨hne, hcard⟩ := (hAdj x hx y hy).mp hxy
  let q := x ∩ y
  have hq : q.card = 2 := hcard
  have hqx : q ⊆ x := Finset.inter_subset_left
  have hqy : q ⊆ y := Finset.inter_subset_right
  let F := T.filter (fun N => q ⊆ N)
  have hsub : ({x, y} : Finset (Finset V)) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzx | hzy
    · rw [hzx]
      exact Finset.mem_filter.mpr ⟨hx, hqx⟩
    · rw [hzy]
      exact Finset.mem_filter.mpr ⟨hy, hqy⟩
  have hF : ({x, y} : Finset (Finset V)) = F :=
    Finset.eq_of_subset_of_card_le hsub (by
      calc
        F.card ≤ 2 := hcap q hq
        _ = ({x, y} : Finset (Finset V)).card := by simp [hne])
  have hcases (z : Finset V) (hz : z ∈ T) (hqz : q ⊆ z) : z = x ∨ z = y := by
    have hzF : z ∈ F := Finset.mem_filter.mpr ⟨hz, hqz⟩
    rw [← hF] at hzF
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hzF
  rcases hA x hx q hqx hq with haq | ⟨z, hz, hqz, haz⟩
  · rcases hB y hy q hqy hq with hbq | ⟨z, hz, hqz, hbz⟩
    · exact (hdis q haq hbq).elim
    · rcases hcases z hz hqz with hzx | hzy
      · rw [hzx] at hbz
        exact Or.inr (Or.inl hbz)
      · rw [hzy] at hbz
        exact Or.inr (Or.inr (Or.inr hbz))
  · rcases hcases z hz hqz with hzx | hzy
    · rw [hzx] at haz
      exact Or.inl haz
    · rw [hzy] at haz
      exact Or.inr (Or.inr (Or.inl haz))

end PaperFour.IncidentOwnership

#print axioms PaperFour.IncidentOwnership.incident_ownership
