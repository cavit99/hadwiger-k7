import PaperFour

namespace PaperFour.ReversibleAvoid
open C21 C21.Graph Finset
open scoped Classical
theorem avoid_other_path : ∀ (G : Graph) (D : Finset (Fin G.n)) (f : Fin G.n → Fin 6) (a i j : Fin 6) (x p : Fin G.n),
    (¬ Within G.graph (fun z => z ∈ D ∧ (f z = a ∨ f z = i ∨ f z = j)) x p) →
    ∀ v, Within G.graph (fun z => z ∈ D ∧ (f z = a ∨ f z = i)) x v →
      ¬ Within G.graph (fun z => z ∈ D ∧ (f z = a ∨ f z = j)) p v := by
  intro G D f a i j x p hxp v hx hv
  exact hxp (Within.trans
    (Within.mono (fun z hz => ⟨hz.1, hz.2.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))⟩) hx)
    (Within.mono (fun z hz => ⟨hz.1, hz.2.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))⟩)
      (Within.reverse hv)))

end PaperFour.ReversibleAvoid

#print axioms PaperFour.ReversibleAvoid.avoid_other_path
