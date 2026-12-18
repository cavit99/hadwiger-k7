import PaperFour.SixFull
import PaperFour.SixReach
import PaperFour.SixOutside
import PaperFour.SixBags
import PaperFour.SixContacts
import PaperFour.BagModel

namespace PaperFour.SixMinor
open C21 C21.Graph Finset
open scoped Classical
theorem six_minor : ∀ (G : Graph) (X : Finset (Fin G.n)), KConnected 7 G → X.card = 6 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G X hconn hcard hclique
  have hsubcard : Fintype.card ↥X = 6 := by
    simpa using hcard
  let e : Fin 6 ≃ ↥X := (Fintype.equivFinOfCardEq hsubcard).symm
  let t : Fin 6 → Fin G.n := fun i => (e i).val
  have ht : Function.Injective t := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hrange : ∀ x, x ∈ X ↔ ∃ i, t i = x := by
    intro x
    constructor
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      exact congrArg (fun y : ↥X => y.val) (e.apply_symm_apply ⟨x, hx⟩)
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (e i).property
  let M : Fin 7 → Finset (Fin G.n) := fun i =>
    if h : i.val < 6 then {t ⟨i.val, h⟩} else Xᶜ
  obtain ⟨hne, hreach, hdisj⟩ :=
    SixBags.six_bags G X t ht hrange
      (SixOutside.six_outside G X hconn hcard)
      (SixReach.six_reach G X hconn hcard)
  exact BagModel.bag_model G M hne hreach hdisj
    (SixContacts.six_contacts G X t ht hrange hclique
      (SixFull.six_full G X hconn hcard))

end PaperFour.SixMinor

#print axioms PaperFour.SixMinor.six_minor
