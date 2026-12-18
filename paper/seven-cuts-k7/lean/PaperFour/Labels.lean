import PaperFour.Quotient

namespace PaperFour.Labels
open C21 C21.Graph Finset
open scoped Classical
theorem colour_labels : ∀ (G : Graph) (q : ℕ), SevenColour.CriticalAt q G →
    ∀ (L : Type) (label : Fin G.n → L) (X Y C : Set (Fin G.n)),
    C ⊆ X → (G.graph.induce C).Connected →
    (∃ a ∈ C, ∃ b ∈ C, a ≠ b) →
    (∀ u ∈ C, ∀ v ∈ C, label u = label v) →
    (∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, G.graph.Adj u v → label u ≠ label v) →
    ∃ f : Fin G.n → Fin q,
      (∀ D ⊆ X, (G.graph.induce D).Connected → (∀ u ∈ D, ∀ v ∈ D, label u = label v) →
        ∀ u ∈ D, ∀ v ∈ D, f u = f v) ∧
      (∀ u v, G.graph.Adj u v → label u ≠ label v → f u ≠ f v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, G.graph.Adj u v → f u ≠ f v) := by
  intro G q critical L label X Y C hCX hc ⟨a, ha, b, hb, hna⟩ hlabel hY
  let J : SimpleGraph (Fin G.n) := {
    Adj := fun u v => G.graph.Adj u v ∧ u ∈ X ∧ v ∈ X ∧ label u = label v
    symm := by
      constructor
      intro u v h
      exact ⟨G.graph.symm.symm u v h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩
    loopless := by
      constructor
      intro u h
      exact G.graph.loopless.irrefl u h.1 }
  have hclass {u v : Fin G.n} (he : J.Reachable u v) :
      u = v ∨ (u ∈ X ∧ v ∈ X ∧ label u = label v) := by
    obtain ⟨p⟩ := he
    induction p with
    | nil => exact Or.inl rfl
    | @cons u k v h _ ih =>
      rcases ih with hk | ⟨_, hv, hl⟩
      · rw [hk] at h
        exact Or.inr h.2
      · exact Or.inr ⟨h.2.1, hv, h.2.2.2.trans hl⟩
  have hreach {D : Set (Fin G.n)} (hDX : D ⊆ X) (hD : (G.graph.induce D).Connected)
      (hl : ∀ u ∈ D, ∀ v ∈ D, label u = label v) (u v : D) : J.Reachable u.1 v.1 := by
    let lift : SimpleGraph.Hom (G.graph.induce D) J :=
      ⟨Subtype.val, fun {x y} hadj => ⟨hadj, hDX x.2, hDX y.2, hl x.1 x.2 y.1 y.2⟩⟩
    exact (hD u v).map lift
  obtain ⟨f, heq, hvalid⟩ := PaperFour.Quotient.colour_components G q critical J
    (by intro u v huv; exact huv.1) a b
    (hreach hCX hc hlabel ⟨a, ha⟩ ⟨b, hb⟩) hna
  refine ⟨f, ?_, ?_, ?_⟩
  · intro D hDX hD hl u hu v hv
    exact heq u v (hreach hDX hD hl ⟨u, hu⟩ ⟨v, hv⟩)
  · intro u v h hl
    exact hvalid u v h fun he =>
      hl ((hclass he).elim (congrArg label) fun hsame => hsame.2.2)
  · intro u hu v hv h
    refine hvalid u v h fun he => ?_
    rcases hclass he with huv | ⟨huX, hvX, hl⟩
    · exact h.ne huv
    · exact hY u ⟨huX, hu⟩ v ⟨hvX, hv⟩ h hl

end PaperFour.Labels

#print axioms PaperFour.Labels.colour_labels
