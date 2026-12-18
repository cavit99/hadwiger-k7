import PaperFour.SharedDouble

namespace PaperFour.OtherExtension
open C21 C21.Graph Finset
open scoped Classical
theorem other_extension : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) (x q : Finset V), (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → x ∈ T → A x → q ⊆ x → q.card = 2 → A q → ∃ y ∈ T, L.Adj x y ∧ B y ∧ x ∩ y = q := by
  classical
  intro V T L A B x q hTriple hOpp hAdj hExtend hx hAx hqx hq hAq
  rcases hExtend x hx q hqx hq with hBq | ⟨y, hy, hqy, hBy⟩
  · exact (hOpp q hAq hBq).elim
  · have hne : x ≠ y := by
      intro hxy
      apply hOpp x hAx
      simpa only [hxy] using hBy
    have hInter : x ∩ y = q :=
      PaperFour.SharedDouble.shared_double V T x y q hTriple hx hy hne hqx hqy hq
    have hCard : (x ∩ y).card = 2 := by
      simpa only [hInter] using hq
    exact ⟨y, hy, (hAdj x hx y hy).2 ⟨hne, hCard⟩, hBy, hInter⟩

end PaperFour.OtherExtension

#print axioms PaperFour.OtherExtension.other_extension
