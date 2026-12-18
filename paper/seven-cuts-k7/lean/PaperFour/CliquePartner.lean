import PaperFour.SameExtra
import PaperFour.TwoExtras

namespace PaperFour.CliquePartner
open C21 C21.Graph Finset
open scoped Classical
theorem unique_partner : ∀ (G : Graph) (F : Finset (Finset (Fin G.n))), (∀ X ∈ F, X.card = 5 ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v)) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    (∀ X : Finset (Fin G.n), X.card = 6 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → False) →
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    (A ∩ B).card = 4 → (A ∩ C).card = 4 → False := by
  intro G F hfive htri hsix A hA B hB C hC hAB hAC hBC hcapB hcapC
  cases Classical.em (∀ x ∈ B \ A, x ∈ C) with
  | inl hsub =>
    exact SameExtra.same_extra G F hfive hsix A hA B hB C hC hAB hAC hBC hcapB hcapC hsub
  | inr hsub =>
    have hex : ∃ x ∈ B \ A, x ∉ C :=
      Classical.byContradiction fun hnex =>
        hsub fun x hx =>
          Classical.byContradiction fun hxc => hnex ⟨x, hx, hxc⟩
    exact TwoExtras.two_extras G F hfive htri A hA B hB C hC hAB hAC hBC hcapB hcapC hex

end PaperFour.CliquePartner

#print axioms PaperFour.CliquePartner.unique_partner
