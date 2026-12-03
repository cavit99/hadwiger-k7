module

public import Paper2.HighTangle.ReceiverSociety

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09 Graph

variable {V : Type}

/-- The exterior keeps every vertex outside the strict interior and
only those edges not already assigned to the disc graph. -/
def receiverCutSociety [Finite V] (G : SimpleGraph V) (K : Graph V (Sym2 V))
    (I : Set V) (Ω : CyclicPerm V) (hΩ : Ω.bar ⊆ Iᶜ) : Society V (Sym2 V) where
  G := ((Graph.ofSimpleGraph G).induce Iᶜ).restrict K.edgeSetᶜ
  Ω := Ω
  finite_V := Set.toFinite _
  finite_E := Set.toFinite _
  bar_subset := hΩ

/-- Cutting along the receiver rim gives an edge-disjoint decomposition
of the host, with precisely the rim vertices shared. -/
theorem receiver_cut_decomposition [Finite V] {G : SimpleGraph V} {K : Graph V (Sym2 V)}
    (hK : K ≤ Graph.ofSimpleGraph G)
    (I : Set V) (Ω : CyclicPerm V) (hΩ : Ω.bar ⊆ Iᶜ)
    (vertices : K.vertexSet = I ∪ Ω.bar)
    (edges : ∀ ⦃e x y⦄, (Graph.ofSimpleGraph G).IsLink e x y →
      x ∈ I ∨ y ∈ I → e ∈ K.edgeSet) :
    let S := receiverCutSociety G K I Ω hΩ
    S.G ≤ Graph.ofSimpleGraph G ∧ K.vertexSet ∩ S.G.vertexSet = S.Ω.bar ∧
      K.vertexSet ∪ S.G.vertexSet = univ ∧
      K.edgeSet ∪ S.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧
      Disjoint K.edgeSet S.G.edgeSet := by
  classical
  intro S
  have extV : S.G.vertexSet = Iᶜ := rfl
  have extE : S.G.edgeSet = ((Graph.ofSimpleGraph G).induce Iᶜ).edgeSet ∩ K.edgeSetᶜ := rfl
  have hle : S.G ≤ Graph.ofSimpleGraph G :=
    Graph.restrict_le.trans (Graph.induce_le (subset_univ _))
  refine ⟨hle, ?_, ?_, ?_, ?_⟩
  · change K.vertexSet ∩ S.G.vertexSet = Ω.bar
    rw [vertices, extV, union_inter_distrib_right, inter_compl_self, empty_union,
      inter_eq_left.2 hΩ]
  · rw [vertices, extV]
    ext v
    change ((v ∈ I ∨ v ∈ Ω.bar) ∨ v ∉ I) ↔ v ∈ (univ : Set V)
    constructor
    · intro _
      exact mem_univ _
    · intro _
      exact (em (v ∈ I)).elim (fun hi => Or.inl (Or.inl hi)) Or.inr
  · refine subset_antisymm (union_subset hK.edgeSet_mono hle.edgeSet_mono) ?_
    intro e he
    by_cases hk : e ∈ K.edgeSet
    · exact Or.inl hk
    · obtain ⟨x, y, link⟩ := (Graph.ofSimpleGraph G).exists_isLink_of_mem_edgeSet he
      have hx : x ∈ Iᶜ := fun h => hk (edges link (Or.inl h))
      have hy : y ∈ Iᶜ := fun h => hk (edges link (Or.inr h))
      exact Or.inr (extE.symm ▸ ⟨(show ((Graph.ofSimpleGraph G).induce Iᶜ).IsLink e x y
        from ⟨link, hx, hy⟩).edge_mem, hk⟩)
  · rw [extE]
    exact disjoint_left.2 (fun _ h₁ h₂ => h₂.2 h₁)

/-- Even when all rim edges are assigned to the disc, a society
separation extends across the strict interior: no edge incident with
the exterior side away from the rim belongs to the disc. -/
theorem receiver_cut_isKConnected [Finite V] {G : SimpleGraph V} {K : Graph V (Sym2 V)}
    (k : ℕ) (hG : Paper2.IsKConnected k G)
    (S : Society V (Sym2 V)) (hK : K ≤ Graph.ofSimpleGraph G) (hS : S.G ≤ Graph.ofSimpleGraph G)
    (rim : K.vertexSet ∩ S.G.vertexSet = S.Ω.bar)
    (vcover : K.vertexSet ∪ S.G.vertexSet = univ)
    (ecover : K.edgeSet ∪ S.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (strict : (K.vertexSet \ S.G.vertexSet).Nonempty) :
    S.IsKConnected k := by
  classical
  intro m hm E₁ E₂ h
  obtain ⟨⟨⟨h₁, h₂, hV, hE, _⟩, hbar⟩, hcard, hne⟩ := h
  let A := E₁.vertexSet \ E₂.vertexSet
  let B := (E₂.vertexSet \ E₁.vertexSet) ∪ (K.vertexSet \ S.G.vertexSet)
  have hA : A.Nonempty := by
    obtain ⟨v, hv, hnot⟩ := not_subset.1 (fun hsub => hne (h₂.vertexSet_mono.antisymm hsub))
    exact ⟨v, (show v ∈ E₁.vertexSet ∪ E₂.vertexSet from hV.symm ▸ hv).resolve_right hnot, hnot⟩
  have hB : B.Nonempty := strict.mono subset_union_right
  have hab : Disjoint A B := disjoint_left.2 fun _ ha hb =>
    hb.elim (fun h => ha.2 h.1) (fun h => h.2 (h₁.vertexSet_mono ha.1))
  have hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb e
    have host : (Graph.ofSimpleGraph G).IsLink s(a, b) a b := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, e⟩
    have noK : s(a, b) ∉ K.edgeSet := by
      intro inside
      have haK := ((hK.isLink_iff inside).2 host).left_mem
      have haΩ : a ∈ S.Ω.bar := rim ▸ ⟨haK, h₁.vertexSet_mono ha.1⟩
      exact ha.2 (hbar haΩ)
    have eS : s(a, b) ∈ S.G.edgeSet := (ecover.symm ▸ host.edge_mem).resolve_left noK
    have link := (hS.isLink_iff eS).2 host
    have hB₂ := hb.resolve_right (fun h => h.2 link.right_mem)
    have e₁₂ : s(a, b) ∈ E₁.edgeSet ∪ E₂.edgeSet := hE.symm ▸ eS
    rcases e₁₂ with h₁e | h₂e
    · exact hB₂.2 ((h₁.isLink_iff h₁e).2 link).right_mem
    · exact ha.2 ((h₂.isLink_iff h₂e).2 link).left_mem
  have hc : (A ∪ B)ᶜ ⊆ E₁.vertexSet ∩ E₂.vertexSet := by
    intro x hx
    have ext : x ∈ S.G.vertexSet := by
      by_contra hn
      have hi : x ∈ K.vertexSet := (vcover.symm ▸ mem_univ x).resolve_right hn
      exact hx (Or.inr (Or.inr ⟨hi, hn⟩))
    rcases (show x ∈ E₁.vertexSet ∪ E₂.vertexSet from hV.symm ▸ ext) with h₁x | h₂x
    · exact ⟨h₁x, by_contra fun hn => hx (Or.inl ⟨h₁x, hn⟩)⟩
    · exact ⟨by_contra fun hn => hx (Or.inr (Or.inl ⟨h₂x, hn⟩)), h₂x⟩
  have hk := (hG.2 A B hA hB hab hsep).trans ((ncard_le_ncard hc).trans hcard)
  exact hm.not_ge hk

end Paper2.HighTangle
