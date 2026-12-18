import PaperFour.CutEquiv
import PaperFour.Order

namespace PaperFour.SevenCutAssembleCriticalAt
open C21 C21.Graph Finset
open scoped Classical
theorem seven_cut_assemble_critical_at : ∀ (G : Graph), SevenColour.CriticalAt 6 G → (∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ v, G.neighbours v ≠ T) → ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)))) → (∀ T : Finset (Fin G.n), KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ v, G.neighbours v ≠ T) → ∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → SevenCutConclusion G := by
  classical
  intro G crit noTriple hasTriple
  intro T hcard hcut
  obtain ⟨a, ha, b, hb, hpath⟩ :=
    (PaperFour.CutEquiv.cut_equiv G T).mp hcut
  have hnoncomplete : ∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v := by
    refine ⟨a, b, ?_, ?_⟩
    · intro hab
      apply hpath
      rw [← hab]
      exact .refl ha
    · intro e
      exact hpath (.step (.refl ha) e hb)
  have hconn : KConnected 7 G :=
    (PaperFour.Order.noncomplete_order G crit hnoncomplete).1
  by_cases h : ∃ v, G.neighbours v = T
  · exact h
  · have hne : ∀ v, G.neighbours v ≠ T := fun v hv => h ⟨v, hv⟩
    exact (noTriple T hconn hcard hcut hne (hasTriple T hconn hcard hcut hne)).elim

end PaperFour.SevenCutAssembleCriticalAt

#print axioms PaperFour.SevenCutAssembleCriticalAt.seven_cut_assemble_critical_at
