module

public import Paper2.Basic
public import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section2d

/-! The local drawing alternative for a region whose only exits lie on
its designated boundary. The cyclic order is retained in both outcomes. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph SimpleGraph GraphMinor

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- The induced face region with the listed cyclic order on its boundary. -/
noncomputable def faceSociety (G : SimpleGraph V) (R : Set V) (L : List V)
    (hL : L.Nodup) (hne : L ≠ []) (hLR : ∀ x ∈ L, x ∈ R) : GM09.Society V (Sym2 V) where
  G := (Graph.ofSimpleGraph G).induce R
  Ω := GM09.CyclicPerm.ofNodupList L hL hne
  finite_V := Set.toFinite _
  finite_E := Set.toFinite _
  bar_subset := hLR

/-- Keeping every edge incident with an interior vertex is enough to
inherit relative four-connectivity. Edges between boundary vertices can
be assigned to other patches. -/
theorem faceSociety_fourConnected_of_preserved (hG : IsKConnected 4 G)
    {J : SimpleGraph V} {R : Set V} {L : List V} (hL : L.Nodup) (hne : L ≠ []) (hlen : 4 ≤ L.length)
    (hLR : ∀ x ∈ L, x ∈ R)
    (hkeep : ∀ u ∈ R, u ∉ L → ∀ v, G.Adj u v → v ∈ R ∧ J.Adj u v) :
    (faceSociety J R L hL hne hLR).IsKConnected 4 := by
  classical
  intro k hk H₁ H₂ hsep
  obtain ⟨⟨⟨hH₁, hH₂, _, hE, _⟩, hbar⟩, hcard, hproper⟩ := hsep
  let A := R \ V(H₂)
  let T := V(H₁) ∩ V(H₂)
  let B := (A ∪ T)ᶜ
  change T.ncard ≤ k at hcard
  have hA : A.Nonempty := by
    by_contra h
    have hle : R ⊆ V(H₂) := fun x hx => by_contra (fun he => h ⟨x, hx, he⟩)
    exact hproper (Subset.antisymm hH₂.vertexSet_mono hle)
  have hAL (x : V) (hx : x ∈ A) : x ∉ L := fun h => hx.2 (hbar h)
  have hb : ∃ x ∈ L, x ∉ T := by
    by_contra! h
    have hle : (L.toFinset : Set V) ⊆ T := fun _ hx => h _ (List.mem_toFinset.mp hx)
    have hc := Set.ncard_le_ncard hle
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hL] at hc
    exact (show ¬ 4 ≤ T.ncard by omega) (hlen.trans hc)
  obtain ⟨b, hbL, hbT⟩ := hb
  have hB : B.Nonempty := ⟨b, fun hb => hb.elim (fun ha => hAL b ha hbL) hbT⟩
  have hAB : Disjoint A B := Set.disjoint_left.2 (fun _ ha hb => hb (Or.inl ha))
  have hsep' := hG.2 A B hA hB hAB ?_
  · have hle : (A ∪ B)ᶜ ⊆ T := by
      intro x hx
      by_contra hxT
      exact hx (Or.inr (fun h => h.elim (fun ha => hx (Or.inl ha)) hxT))
    exact (show ¬ 4 ≤ T.ncard by omega) (hsep'.trans (Set.ncard_le_ncard hle))
  · intro a ha b hb hab
    obtain ⟨hR, hJ⟩ := hkeep a ha.1 (hAL a ha) b hab
    have hl : (faceSociety J R L hL hne hLR).G.IsLink s(a, b) a b := by
      change ((Graph.ofSimpleGraph J).induce R).IsLink s(a, b) a b
      rw [Graph.induce_isLink, Graph.ofSimpleGraph_isLink]
      exact ⟨⟨rfl, hJ⟩, ha.1, hR⟩
    have he : s(a, b) ∈ E(H₁) ∪ E(H₂) := by
      rw [hE]
      exact hl.edge_mem
    rcases he with he | he
    · have hHb₂ : b ∈ V(H₂) := by
        by_contra h
        exact hb (Or.inl ⟨hR, h⟩)
      exact hb (Or.inr ⟨((hH₁.isLink_iff he).mpr hl).right_mem, hHb₂⟩)
    · exact ha.2 (((hH₂.isLink_iff he).mpr hl).left_mem)

/-- A region with at least four boundary vertices inherits relative
four-connectivity when every edge leaving the region starts on the boundary. -/
theorem faceSociety_fourConnected (hG : IsKConnected 4 G)
    {R : Set V} {L : List V} (hL : L.Nodup) (hne : L ≠ []) (hlen : 4 ≤ L.length)
    (hLR : ∀ x ∈ L, x ∈ R)
    (no_exit : ∀ u ∈ R, u ∉ L → ∀ v, G.Adj u v → v ∈ R) :
    (faceSociety G R L hL hne hLR).IsKConnected 4 :=
  faceSociety_fourConnected_of_preserved hG hL hne hlen hLR
    (fun u hu hL v h => ⟨no_exit u hu hL v h, h⟩)

/-- Graph Minors IX (2.3) turns a tripod into a cross or a separation
of order at most three. Relative four-connectivity excludes the
separation, leaving (2.4) to give a rural drawing in the absence of a cross. -/
theorem faceSociety_rural_or_cross_of_preserved (hG : IsKConnected 4 G)
    {J : SimpleGraph V} {R : Set V} {L : List V} (hL : L.Nodup) (hne : L ≠ []) (hlen : 4 ≤ L.length)
    (hLR : ∀ x ∈ L, x ∈ R)
    (hkeep : ∀ u ∈ R, u ∉ L → ∀ v, G.Adj u v → v ∈ R ∧ J.Adj u v) :
    let F := faceSociety J R L hL hne hLR
    F.IsRuralSociety ∨ ∃ Q₁ Q₂ : Graph V (Sym2 V), F.IsCross Q₁ Q₂ := by
  classical
  let F := faceSociety J R L hL hne hLR
  have hF : F.IsKConnected 4 := faceSociety_fourConnected_of_preserved hG hL hne hlen hLR hkeep
  by_cases hcross : ∃ Q₁ Q₂ : Graph V (Sym2 V), F.IsCross Q₁ Q₂
  · exact Or.inr hcross
  · apply Or.inl (F.theorem_2_4_proof (fun k hk => hF k (hk.trans (by decide))) hcross ?_)
    rintro ⟨P₁, P₂, P₃, htripod⟩
    obtain ⟨H₁, H₂, hsep, _⟩ := (GM09.theorem_2_3_proof F htripod).resolve_left hcross
    exact hF 3 (by decide) H₁ H₂ hsep.1

theorem faceSociety_rural_or_cross (hG : IsKConnected 4 G)
    {R : Set V} {L : List V} (hL : L.Nodup) (hne : L ≠ []) (hlen : 4 ≤ L.length)
    (hLR : ∀ x ∈ L, x ∈ R)
    (no_exit : ∀ u ∈ R, u ∉ L → ∀ v, G.Adj u v → v ∈ R) :
    let F := faceSociety G R L hL hne hLR
    F.IsRuralSociety ∨ ∃ Q₁ Q₂ : Graph V (Sym2 V), F.IsCross Q₁ Q₂ :=
  faceSociety_rural_or_cross_of_preserved hG hL hne hlen hLR
    (fun u hu hL v h => ⟨no_exit u hu hL v h, h⟩)

end Paper2.ExtNT2016
