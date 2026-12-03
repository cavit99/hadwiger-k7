module

public import GraphMinor.GM09.Section9
import GraphMinor.GM09.DiscDrawing

/-! Connectivity of truncations and restriction of the marked toes of a nest. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

/-- A small separation of the core of a composition lifts by keeping the
whole neighbourhood on the side containing the inner boundary. -/
theorem connected_core_of_composition {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} {k : ℕ} (hconn : S.IsKConnected k) (hcomp : S.IsComposition S₀ N) :
    S₀.IsKConnected k := by
  intro m hm A B hsep
  have h := hcomp.1.1
  have hAB := hsep.1.1
  have hAS : A ≤ S.G := hAB.1.trans h.1
  have hBS : B ≤ S.G := hAB.2.1.trans h.1
  let B' := subgraphUnion S.G B N.G
  have hbar (x : V) (hx : x ∈ V(S₀.G)) (hxN : x ∈ V(N.G)) : x ∈ V(B) :=
    hsep.1.2 (hcomp.2.2.2.symm ▸ ⟨hx, hxN⟩)
  apply hconn m hm A B'
  refine ⟨⟨⟨hAS, subgraphUnion_le hBS h.2.1, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [vertexSet_subgraphUnion, ← union_assoc, hAB.2.2.1, h.2.2.1]
  · rw [edgeSet_subgraphUnion hBS h.2.1, ← union_assoc, hAB.2.2.2.1, h.2.2.2.1]
  · rw [edgeSet_subgraphUnion hBS h.2.1, disjoint_union_right]
    exact ⟨hAB.2.2.2.2, h.2.2.2.2.mono_left hAB.1.edgeSet_mono⟩
  · rw [vertexSet_subgraphUnion]
    exact fun x hx => Or.inr (hcomp.1.2 hx)
  · refine (ncard_le_ncard ?_ (S₀.finite_V.subset (inter_subset_left.trans hAB.1.vertexSet_mono))).trans
      hsep.2.1
    rintro x ⟨hx, hxB | hxN⟩
    · exact ⟨hx, hxB⟩
    · exact ⟨hx, hbar x (hAB.1.vertexSet_mono hx) hxN⟩
  · intro he
    apply hsep.2.2
    refine hAB.2.1.vertexSet_mono.antisymm ?_
    intro x hx
    have hmem : x ∈ V(B') := he.symm ▸ h.1.vertexSet_mono hx
    rcases hmem with hxB | hxN
    · exact hxB
    · exact hbar x hx hxN

/-- Restricting the outer cyclic order to the marked toes of a configuration
preserves the graph, the core and every ring of the nest. -/
theorem nested_restrictOmega {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    {s : ℕ} (hcomp : S.IsComposition S₀ N) (hnest : N.HasBreadthGe s)
    {Y : Set V} (hY : Y ⊆ S.Ω.bar) :
    ∃ N' : Neighborhood V E, (S.restrictOmega Y hY).IsComposition S₀ N' ∧
      N'.G = N.G ∧ N'.HasBreadthGe s := by
  obtain ⟨P, C, hC, hd, D, hD, hDsub, hDmono⟩ := hnest
  have hYN : Y ⊆ N.Ω.bar := hcomp.2.1.symm ▸ hY
  let Ω' := S.Ω.restrict Y hY
  have hbar' : Ω'.bar = Y := S.Ω.restrict_bar hY
  have hbar : Ω'.bar ⊆ N.Ω.bar := hbar' ▸ hYN
  have hcw : ∀ a b c, Ω'.IsClockwise3 a b c → N.Ω.IsClockwise3 a b c := by
    intro a b c hc
    rw [hcomp.2.1]
    exact ((S.Ω.isClockwise3_restrict_iff hY).mp hc).2.2.2
  obtain ⟨φ, hφ, hφagree⟩ := P.agrees_Δ
  obtain ⟨f, f', Γ, Δ₀, hf, hf', hleft, _, hfsub, hΔ₀, hΔ₀sub, _, hU, _, _, hdraw, _, _,
    hbd, hbd₀, hagree, hagree₀⟩ :=
    exists_clean_presentation_of_restrict_outer (hbar.trans N.bar_subset) hbar hcw
      P.Γ P.Δ P.Δ₀ P.isClosedDisc_Δ P.Δ₀_subset_Δ P.U_subset
      P.mem_bd_Δ_iff P.mem_bd_Δ₀_iff φ hφagree P.agrees_Δ₀
  let N' : Neighborhood V E := {N with Ω := Ω', bar_subset := hbar.trans N.bar_subset}
  let P' : Presentation N' :=
    ⟨Γ, P.Δ, Δ₀, P.isClosedDisc_Δ, hΔ₀sub, hU, hbd, hbd₀, ⟨φ, hφ, hagree⟩, hagree₀⟩
  have hc' : (S.restrictOmega Y hY).IsComposition S₀ N' :=
    ⟨⟨hcomp.1.1, hbar.trans N.bar_subset⟩, rfl, hcomp.2.2.1, hcomp.2.2.2⟩
  refine ⟨N', hc', rfl, P', C, hC, hd, fun i => f '' D i, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hdisc, hbdD⟩ := hD i
    have hsub := (hDsub i).2
    obtain ⟨hd', hb'⟩ := hdisc.image (hf.mono hsub) (hf'.mono (image_mono hsub)) (hleft.mono hsub)
    refine ⟨hd', ?_⟩
    change subBd (f '' D i) = graphDrawingSubgraphU Γ (C i)
    rw [subBd_eq_discBd_plane hd', hb', ← subBd_eq_discBd_plane hdisc, hbdD, hdraw]
  · intro i
    change Δ₀ ⊆ f '' D i ∧ f '' D i ⊆ P.Δ
    rw [hΔ₀]
    exact ⟨image_mono (hDsub i).1, (image_mono (hDsub i).2).trans hfsub⟩
  · exact fun i j hij => image_mono (hDmono i j hij)

end Paper2.ExtLinkages
