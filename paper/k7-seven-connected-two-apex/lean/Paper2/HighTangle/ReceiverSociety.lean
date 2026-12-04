module

public import Paper2.HighTangle.LowContact
public import Paper2.HighTangle.Society

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09 Graph

variable {V : Type}

/-- Remove the strict interior of the receiver disc. Its rim, in the
drawn cyclic order, is the boundary of the exterior society. -/
def receiverExteriorSociety [Finite V] (G : SimpleGraph V) (I : Set V) (Ω : CyclicPerm V)
    (hΩ : Ω.bar ⊆ Iᶜ) : Society V (Sym2 V) where
  G := (Graph.ofSimpleGraph G).induce Iᶜ
  Ω := Ω
  finite_V := Set.toFinite _
  finite_E := Set.toFinite _
  bar_subset := hΩ

/-- A society separation of the exterior extends to the host by putting
the whole strict interior on the side containing the rim. -/
theorem receiverExteriorSociety_isKConnected [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : Paper2.IsKConnected k G) (I : Set V) (hI : I.Nonempty) (Ω : CyclicPerm V)
    (hΩ : Ω.bar ⊆ Iᶜ) (guard : boundary G I ⊆ Ω.bar) :
    (receiverExteriorSociety G I Ω hΩ).IsKConnected k := by
  classical
  let S := receiverExteriorSociety G I Ω hΩ
  intro m hm E₁ E₂ h
  obtain ⟨⟨⟨h₁, h₂, hV, hE, _⟩, hbar⟩, hcard, hne⟩ := h
  let A := E₁.vertexSet \ E₂.vertexSet
  let B := (E₂.vertexSet \ E₁.vertexSet) ∪ I
  have hV₁ : E₁.vertexSet ⊆ Iᶜ := h₁.vertexSet_mono
  have hA : A.Nonempty := by
    obtain ⟨v, hv, hnot⟩ := not_subset.1 (fun hsub => hne (h₂.vertexSet_mono.antisymm hsub))
    exact ⟨v, (show v ∈ E₁.vertexSet ∪ E₂.vertexSet from hV.symm ▸ hv).resolve_right hnot, hnot⟩
  have hB : B.Nonempty := hI.mono subset_union_right
  have hd : Disjoint A B := disjoint_left.2 fun _ ha hb =>
    hb.elim (fun h => ha.2 h.1) (hV₁ ha.1)
  have hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb e
    rcases hb with hb | hb
    · have hV₂ : E₂.vertexSet ⊆ Iᶜ := h₂.vertexSet_mono
      have el : S.G.IsLink s(a, b) a b := by
        change ((Graph.ofSimpleGraph G).induce Iᶜ).IsLink s(a, b) a b
        rw [Graph.induce_isLink, Graph.ofSimpleGraph_isLink]
        exact ⟨⟨rfl, e⟩, hV₁ ha.1, hV₂ hb.1⟩
      have he : s(a, b) ∈ E₁.edgeSet ∪ E₂.edgeSet := hE.symm ▸ el.edge_mem
      rcases he with h₁e | h₂e
      · exact hb.2 ((h₁.isLink_iff h₁e).2 el).right_mem
      · exact ha.2 ((h₂.isLink_iff h₂e).2 el).left_mem
    · exact ha.2 (hbar (guard ⟨hV₁ ha.1, b, hb, e⟩))
  have hc : (A ∪ B)ᶜ ⊆ E₁.vertexSet ∩ E₂.vertexSet := by
    intro x hx
    have hxI : x ∉ I := fun h => hx (Or.inr (Or.inr h))
    have hxS : x ∈ S.G.vertexSet := hxI
    rcases (show x ∈ E₁.vertexSet ∪ E₂.vertexSet from hV.symm ▸ hxS) with h₁x | h₂x
    · exact ⟨h₁x, by_contra fun hnot => hx (Or.inl ⟨h₁x, hnot⟩)⟩
    · exact ⟨by_contra fun hnot => hx (Or.inr (Or.inl ⟨h₂x, hnot⟩)), h₂x⟩
  have hk := (hG.2 A B hA hB hd hsep).trans ((ncard_le_ncard hc).trans hcard)
  exact hm.not_ge hk

end Paper2.HighTangle
