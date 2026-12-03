module

public import Paper2.ExtMader.CriticalColouring

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set TreeContraction

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- The contraction partition retains `C`, the components of `X \ C`, and all
singletons outside `X`. Their colours lift to `Y` when all their traces there
are independent. -/
theorem sixColourable_after_component_contractions (critical : MinorMinimalNonSixColourable G)
    {X C Y : Set V} (hCX : C ⊆ X) (hc : (G.induce C).Connected)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (h₁ : G.IsIndepSet (Y ∩ C)) (h₂ : G.IsIndepSet (Y ∩ (X \ C))) :
    ∃ f : V → Fin 6,
      (∀ u ∈ C, ∀ v ∈ C, f u = f v) ∧
      (∀ u ∈ X \ C, ∀ v ∈ X \ C, G.Adj u v → f u = f v) ∧
      (∀ u ∈ C, ∀ v ∈ X \ C, G.Adj u v → f u ≠ f v) ∧
      ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → f u ≠ f v := by
  let J : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ u ∈ X ∧ v ∈ X ∧ (u ∈ C ↔ v ∈ C)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  let q := J.connectedComponentMk
  have hclass {u v : V} (he : q u = q v) : u = v ∨ (u ∈ X ∧ v ∈ X ∧ (u ∈ C ↔ v ∈ C)) := by
    obtain ⟨p⟩ := ConnectedComponent.exact he
    clear he
    induction p with
    | nil => exact Or.inl rfl
    | @cons u k v h _ ih =>
      have h' : G.Adj u k ∧ u ∈ X ∧ k ∈ X ∧ (u ∈ C ↔ k ∈ C) := h
      rcases ih with rfl | ⟨_, hv, hcv⟩
      · exact Or.inr h'.2
      · exact Or.inr ⟨h'.2.1, hv, h'.2.2.2.trans hcv⟩
  have hsame (u : C) (v : C) : q u.1 = q v.1 := by
    let lift : G.induce C →g J := ⟨Subtype.val, fun {x y} h =>
      ⟨h, hCX x.2, hCX y.2, iff_of_true x.2 y.2⟩⟩
    exact ConnectedComponent.sound ((hc u v).map lift)
  have hs : Function.Surjective q := Quot.mk_surjective
  have : Finite J.ConnectedComponent := Finite.of_surjective q hs
  have hsmaller : order J.ConnectedComponent < order V := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite J.ConnectedComponent
    simp only [order, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_surjective_not_injective q hs (fun h => hne (h (hsame ⟨a,ha⟩ ⟨b,hb⟩)))
  have hconn (i : J.ConnectedComponent) : (G.induce (q ⁻¹' {i})).Connected := by
    let lift : i.toSimpleGraph →g G.induce (q ⁻¹' {i}) := ⟨fun x => ⟨x.1, x.2⟩, fun h => h.1⟩
    exact i.connected_toSimpleGraph.map lift (fun x => ⟨⟨x.1,x.2⟩, rfl⟩)
  obtain ⟨col⟩ := sixColourable_of_smaller_minor critical hsmaller ⟨quotientMinorModel G q hconn⟩
  let f := col ∘ q
  have hvalid {u v : V} (h : G.Adj u v) (he : q u ≠ q v) : f u ≠ f v :=
    col.valid (quotientGraph_adj h he)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact fun u hu v hv => congrArg col (hsame ⟨u,hu⟩ ⟨v,hv⟩)
  · intro u hu v hv h
    exact congrArg col (ConnectedComponent.sound
      (show J.Adj u v from ⟨h, hu.1, hv.1, iff_of_false hu.2 hv.2⟩).reachable)
  · intro u hu v hv h
    refine hvalid h fun he => ?_
    rcases hclass he with ho | ⟨_,_,hm⟩
    · exact h.ne ho
    · exact hv.2 (hm.1 hu)
  · intro u hu v hv h
    refine hvalid h fun he => ?_
    rcases hclass he with ho | ⟨huX,hvX,hm⟩
    · exact h.ne ho
    · by_cases huC : u ∈ C
      · exact h₁ ⟨hu, huC⟩ ⟨hv, hm.1 huC⟩ h.ne h
      · exact h₂ ⟨hu, huX, huC⟩ ⟨hv, hvX, fun hvC => huC (hm.2 hvC)⟩ h.ne h

end Paper2.ExtMader
