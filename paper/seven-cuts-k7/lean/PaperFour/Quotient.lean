import PaperFour
import Paper2.ExtMader.ComponentColouring

namespace PaperFour.Quotient
open C21 C21.Graph Finset
open scoped Classical
theorem colour_components : ∀ (G : Graph) (q : ℕ), SevenColour.CriticalAt q G →
    ∀ J : SimpleGraph (Fin G.n), J ≤ G.graph →
    ∀ a b, J.Reachable a b → a ≠ b →
    ∃ f : Fin G.n → Fin q, (∀ u v, J.Reachable u v → f u = f v) ∧
      ∀ u v, G.graph.Adj u v → ¬ J.Reachable u v → f u ≠ f v := by
  intro G q hcrit J hJG a b hab hne
  let qc : Fin G.n → J.ConnectedComponent := J.connectedComponentMk
  have hs : Function.Surjective qc := Quot.mk_surjective
  letI : Finite J.ConnectedComponent := Finite.of_surjective qc hs
  letI : Fintype J.ConnectedComponent := Fintype.ofFinite J.ConnectedComponent
  have hlt : Fintype.card J.ConnectedComponent < G.n := by
    simpa only [Fintype.card_fin] using
      Fintype.card_lt_of_surjective_not_injective qc hs
        (fun hinj => hne (hinj (SimpleGraph.ConnectedComponent.sound hab)))
  let e : J.ConnectedComponent ≃ Fin (Fintype.card J.ConnectedComponent) :=
    Fintype.equivFin J.ConnectedComponent
  let φ : Fin G.n → Fin (Fintype.card J.ConnectedComponent) := fun v => e (qc v)
  have hconn : ∀ i : Fin (Fintype.card J.ConnectedComponent),
      (SimpleGraph.induce (φ ⁻¹' {i}) G.graph).Connected := by
    intro i
    have hset : φ ⁻¹' {i} = qc ⁻¹' {e.symm i} := by
      ext v
      simp only [φ, Set.mem_preimage, Set.mem_singleton_iff]
      exact (Equiv.eq_symm_apply e).symm
    rw [hset]
    let c : J.ConnectedComponent := e.symm i
    let lift : c.toSimpleGraph →g SimpleGraph.induce (qc ⁻¹' {c}) G.graph :=
      ⟨fun x => ⟨x.1, x.2⟩, fun h => hJG h⟩
    exact c.connected_toSimpleGraph.map lift (fun x => ⟨⟨x.1, x.2⟩, rfl⟩)
  let H : Graph :=
    { n := Fintype.card J.ConnectedComponent
      graph := Paper2.TreeContraction.quotientGraph G.graph φ }
  have M : Model H.graph G.graph :=
    C21.Model.ofPaper2 (Paper2.ExtMader.quotientMinorModel G.graph φ hconn)
  have hproper : H.ProperMinor G :=
    ⟨⟨M⟩, fun hiso => by
      obtain ⟨iso⟩ := hiso
      have hne_card : Fintype.card (Fin H.n) ≠ Fintype.card (Fin G.n) := by
        simpa only [Fintype.card_fin] using hlt.ne
      first
        | exact hne_card (Fintype.card_congr iso.toEquiv)
        | exact hne_card (Fintype.card_congr iso.toEquiv).symm⟩
  rcases hcrit with ⟨_, hcol⟩
  obtain ⟨col⟩ := hcol H hproper
  refine ⟨col ∘ φ, ?_, ?_⟩
  · intro u v huv
    exact congrArg (fun x => col (e x)) (SimpleGraph.ConnectedComponent.sound huv)
  · intro u v h hn
    exact col.valid (Paper2.TreeContraction.quotientGraph_adj h (fun heq =>
      hn (SimpleGraph.ConnectedComponent.exact (e.injective heq))))

end PaperFour.Quotient

#print axioms PaperFour.Quotient.colour_components
