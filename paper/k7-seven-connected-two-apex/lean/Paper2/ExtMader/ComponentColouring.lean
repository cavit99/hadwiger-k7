module

public import Paper2.ExtMader.CriticalColouring

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph Set TreeContraction

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- Contract the components of a spanning subgraph. An edge retains
different colours if its endpoints are in different components. -/
theorem sixColourable_after_edge_contractions (critical : MinorMinimalNonSixColourable G)
    {J : SimpleGraph V} (hJG : J ≤ G) {a b : V} (hab : J.Reachable a b) (hne : a ≠ b) :
    ∃ f : V → Fin 6, (∀ ⦃u v⦄, J.Reachable u v → f u = f v) ∧
      ∀ ⦃u v⦄, G.Adj u v → ¬ J.Reachable u v → f u ≠ f v := by
  let q := J.connectedComponentMk
  have hs : Function.Surjective q := Quot.mk_surjective
  have : Finite J.ConnectedComponent := Finite.of_surjective q hs
  have hsmaller : order J.ConnectedComponent < order V := by
    let := Fintype.ofFinite V
    let := Fintype.ofFinite J.ConnectedComponent
    simp only [order, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_surjective_not_injective q hs
      (fun h => hne (h (ConnectedComponent.sound hab)))
  have hconn (i : J.ConnectedComponent) : (G.induce (q ⁻¹' {i})).Connected := by
    let lift : i.toSimpleGraph →g G.induce (q ⁻¹' {i}) :=
      ⟨fun x => ⟨x.1, x.2⟩, fun h => hJG h⟩
    exact i.connected_toSimpleGraph.map lift (fun x => ⟨⟨x.1,x.2⟩, rfl⟩)
  obtain ⟨col⟩ := sixColourable_of_smaller_minor critical hsmaller ⟨quotientMinorModel G q hconn⟩
  exact ⟨col ∘ q, fun {_ _} h => congrArg col (ConnectedComponent.sound h),
    fun {_ _} h hn => col.valid (quotientGraph_adj h fun he => hn (ConnectedComponent.exact he))⟩

/-- Contract the connected components of each labelled part of one shore.
Every edge between different parts keeps different endpoint colours. -/
theorem sixColourable_after_label_contractions (critical : MinorMinimalNonSixColourable G)
    {L : Sort*} {X Y : Set V} (label : V → L) {a b : V} {C : Set V}
    (hCX : C ⊆ X) (hc : (G.induce C).Connected) (ha : a ∈ C) (hb : b ∈ C)
    (hna : a ≠ b) (hlabel : ∀ u ∈ C, label u = label a)
    (hY : ∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, G.Adj u v → label u ≠ label v) :
    ∃ f : V → Fin 6,
      (∀ D ⊆ X, (G.induce D).Connected → (∀ u ∈ D, ∀ v ∈ D, label u = label v) →
        ∀ u ∈ D, ∀ v ∈ D, f u = f v) ∧
      (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → label u = label v → f u = f v) ∧
      (∀ u v, G.Adj u v → label u ≠ label v → f u ≠ f v) ∧
      ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → f u ≠ f v := by
  let J : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ u ∈ X ∧ v ∈ X ∧ label u = label v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hclass {u v : V} (he : J.Reachable u v) : u = v ∨ (u ∈ X ∧ v ∈ X ∧ label u = label v) := by
    obtain ⟨p⟩ := he
    induction p with
    | nil => exact Or.inl rfl
    | @cons u k v h _ ih =>
      have h' : G.Adj u k ∧ u ∈ X ∧ k ∈ X ∧ label u = label k := h
      rcases ih with rfl | ⟨_, hv, hl⟩
      · exact Or.inr h'.2
      · exact Or.inr ⟨h'.2.1, hv, h'.2.2.2.trans hl⟩
  have hreach {D : Set V} (hDX : D ⊆ X) (hD : (G.induce D).Connected)
      (hl : ∀ u ∈ D, ∀ v ∈ D, label u = label v) (u v : D) : J.Reachable u.1 v.1 := by
    let lift : G.induce D →g J := ⟨Subtype.val, fun {x y} h =>
      ⟨h, hDX x.2, hDX y.2, hl x x.2 y y.2⟩⟩
    exact (hD u v).map lift
  obtain ⟨f, heq, hvalid⟩ := sixColourable_after_edge_contractions critical
    (show J ≤ G from fun _ _ h => h.1)
    (hreach hCX hc (fun u hu v hv => (hlabel u hu).trans (hlabel v hv).symm) ⟨a,ha⟩ ⟨b,hb⟩) hna
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact fun D hD hc hl u hu v hv => heq (hreach hD hc hl ⟨u,hu⟩ ⟨v,hv⟩)
  · exact fun u hu v hv h hl => heq (show J.Adj u v from ⟨h, hu, hv, hl⟩).reachable
  · intro u v h hl
    exact hvalid h (fun he => hl ((hclass he).elim (congrArg label) fun h => h.2.2))
  · intro u hu v hv h
    refine hvalid h fun he => ?_
    rcases hclass he with he | ⟨huX,hvX,hl⟩
    · exact h.ne he
    · exact hY u ⟨huX,hu⟩ v ⟨hvX,hv⟩ h hl

/-- Contract a connected set and the components of the remainder on one
shore. The colouring of the quotient lifts to the other shore when its
traces in the two labelled parts are independent. -/
theorem sixColourable_after_component_contractions (critical : MinorMinimalNonSixColourable G)
    {X C Y : Set V} (hCX : C ⊆ X) (hc : (G.induce C).Connected)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (h₁ : G.IsIndepSet (Y ∩ C)) (h₂ : G.IsIndepSet (Y ∩ (X \ C))) :
    ∃ f : V → Fin 6,
      (∀ u ∈ C, ∀ v ∈ C, f u = f v) ∧
      (∀ u ∈ X \ C, ∀ v ∈ X \ C, G.Adj u v → f u = f v) ∧
      (∀ u ∈ C, ∀ v ∈ X \ C, G.Adj u v → f u ≠ f v) ∧
      ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → f u ≠ f v := by
  let label (u : V) := u ∈ C
  have hlabel (u : V) (hu : u ∈ C) : label u = label a := propext (iff_of_true hu ha)
  have hY (u : V) (hu : u ∈ X ∩ Y) (v : V) (hv : v ∈ X ∩ Y) (h : G.Adj u v) :
      label u ≠ label v := by
    intro hl
    have hm : u ∈ C ↔ v ∈ C := Iff.of_eq hl
    by_cases huC : u ∈ C
    · exact h₁ ⟨hu.2, huC⟩ ⟨hv.2, hm.1 huC⟩ h.ne h
    · exact h₂ ⟨hu.2, hu.1, huC⟩ ⟨hv.2, hv.1, fun hvC => huC (hm.2 hvC)⟩ h.ne h
  obtain ⟨f, hC, heq, hne, hY⟩ :=
    sixColourable_after_label_contractions critical label hCX hc ha hb hne hlabel hY
  refine ⟨f, hC C hCX hc (fun u hu v hv => (hlabel u hu).trans (hlabel v hv).symm), ?_, ?_, hY⟩
  · exact fun u hu v hv h => heq u hu.1 v hv.1 h (propext (iff_of_false hu.2 hv.2))
  · exact fun u hu v hv h => hne u v h (fun he => hv.2 ((Iff.of_eq he).1 hu))

end Paper2.ExtMader
