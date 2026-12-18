import PaperFour.Bundle

namespace PaperFour.ResidualTouch
open C21 C21.Graph Finset
open scoped Classical
theorem touch_or_internal {G : Graph} {D C : Finset (Fin G.n)}
    {x y : Fin G.n} (hx : x ∈ D \ C)
    (p : Within G.graph (fun z => z ∈ D) x y) :
    (∃ w ∈ D \ C, Within G.graph (fun z => z ∈ D \ C) x w ∧
        ∃ u ∈ C, G.graph.Adj w u) ∨
      y ∈ D \ C ∧ Within G.graph (fun z => z ∈ D \ C) x y := by
  exact @Within.rec (Fin G.n) G.graph (fun z => z ∈ D) x
    (motive := fun b _ =>
      (∃ w ∈ D \ C, Within G.graph (fun z => z ∈ D \ C) x w ∧
          ∃ u ∈ C, G.graph.Adj w u) ∨
        b ∈ D \ C ∧ Within G.graph (fun z => z ∈ D \ C) x b)
    (fun _ => Or.inr ⟨hx, Within.refl hx⟩)
    (fun {prev cur} _q adj hz ih => by
      rcases ih with htouch | ⟨hprev, hpath⟩
      · exact Or.inl htouch
      · by_cases hC : cur ∈ C
        · exact Or.inl ⟨prev, hprev, hpath, cur, hC, adj⟩
        · have hcur : cur ∈ D \ C := mem_sdiff.mpr ⟨hz, hC⟩
          exact Or.inr ⟨hcur, Within.step hpath adj hcur⟩)
    y p
theorem residual_touches : ∀ (G : Graph) (D C : Finset (Fin G.n)), C ⊆ D → C.Nonempty →
    (∀ x ∈ D, ∀ y ∈ D, Within G.graph (fun z => z ∈ D) x y) →
    ∀ x ∈ D \ C, ∃ y ∈ D \ C, Within G.graph (fun z => z ∈ D \ C) x y ∧
      ∃ z ∈ C, G.graph.Adj y z := by
  intro G D C hsub hCne hD x hx
  obtain ⟨c, hc⟩ := hCne
  have hxD : x ∈ D := (mem_sdiff.mp hx).1
  have hcD : c ∈ D := hsub hc
  have hpath : Within G.graph (fun z => z ∈ D) x c := hD x hxD c hcD
  rcases touch_or_internal hx hpath with htouch | ⟨hcDC, _⟩
  · exact htouch
  · simp [mem_sdiff] at hcDC
    exact False.elim (hcDC.2 hc)

end PaperFour.ResidualTouch

#print axioms PaperFour.ResidualTouch.residual_touches
