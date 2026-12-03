module

public import GraphMinor.GM09.Section6b
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section4a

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

private theorem crooked_empty_of_rural {V E : Type} {S : Society V E}
    (hrural : S.IsRuralSociety) {Q : Set (Graph V E)} (hQ : S.IsCrookedTransaction Q) :
    Q = ∅ := by
  obtain ⟨Ω₀, h₀, hemp, hr⟩ := hrural
  let N : Neighborhood V E := ⟨S.G, S.Ω, Ω₀, S.finite_V, S.finite_E, S.bar_subset, h₀⟩
  let S₀ : Society V E := ⟨⊥, Ω₀, finite_empty, finite_empty, by rw [hemp]; exact empty_subset _⟩
  have hcomp : S.IsComposition S₀ N := by
    refine ⟨⟨⟨bot_le, le_rfl, empty_union _, empty_union _, empty_disjoint _⟩,
      S.bar_subset⟩, rfl, rfl, ?_⟩
    change Ω₀.bar = ∅ ∩ V(S.G)
    rw [hemp, empty_inter]
  obtain ⟨_, _, hF⟩ := hQ.1
  apply eq_empty_iff_forall_notMem.mpr
  intro P hP
  obtain ⟨_, _, h⟩ := hF.1.1 P hP
  exact forall_not_le_right_of_isCrookedTransaction hcomp hr hQ P hP h.1.le

/-- A rural core with a rural exterior makes the whole four-connected
society rural. Any cross in the whole society would project to a crooked
transaction in the rural core. -/
theorem rural_of_rural_core {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    (hconn : S.IsKConnected 4) (hcomp : S.IsComposition S₀ N)
    (hN : N.IsRural) (hS₀ : S₀.IsRuralSociety) : S.IsRuralSociety := by
  have hnc : ¬ ∃ P Q : Graph V E, S.IsCross P Q := by
    rintro ⟨P, Q, hcross⟩
    obtain ⟨hcrooked, hcard⟩ := Society.OmegaPathsCross.isCrookedTransaction_pair S hcross
    obtain ⟨T, hT, hTcard⟩ := theorem_9_1_proof hcomp hN hcrooked (le_of_eq hcard.symm)
    rw [crooked_empty_of_rural hS₀ hT, ncard_empty] at hTcard
    omega
  apply S.theorem_2_4_proof (fun m hm => hconn m (by omega)) hnc
  rintro ⟨P, Q, R, htripod⟩
  obtain ⟨A, B, hsep, _⟩ := (theorem_2_3_proof S htripod).resolve_left hnc
  exact hconn 3 (by decide) A B hsep.1

private theorem separation_deleteVertices {V E : Type} {G A B : Graph V E}
    (h : GM06.IsGraphSeparation G A B) (X : Set V) :
    GM06.IsGraphSeparation (deleteVertices G X) (deleteVertices A X) (deleteVertices B X) := by
  have mono {H : Graph V E} (hle : H ≤ G) : deleteVertices H X ≤ deleteVertices G X := by
    refine ⟨sdiff_le_sdiff_right hle.vertexSet_mono, fun e a b ha => ?_⟩
    rw [deleteVertices_isLink] at ha ⊢
    exact ⟨ha.1.mono hle, ha.2⟩
  refine ⟨mono h.1, mono h.2.1, ?_, ?_, h.2.2.2.2.mono
    (deleteVertices_le A X).edgeSet_mono (deleteVertices_le B X).edgeSet_mono⟩
  · simp only [vertexSet_deleteVertices, ← union_sdiff_distrib, h.2.2.1]
  · apply subset_antisymm (union_subset (mono h.1).edgeSet_mono (mono h.2.1).edgeSet_mono)
    intro e he
    obtain ⟨x, y, hxy⟩ := (deleteVertices G X).exists_isLink_of_mem_edgeSet he
    rw [deleteVertices_isLink] at hxy
    rcases h.2.2.2.1 ▸ hxy.1.edge_mem with heA | heB
    · exact Or.inl ((deleteVertices_isLink A X).mpr ⟨(h.1.isLink_iff heA).mpr hxy.1, hxy.2⟩).edge_mem
    · exact Or.inr ((deleteVertices_isLink B X).mpr ⟨(h.2.1.isLink_iff heB).mpr hxy.1, hxy.2⟩).edge_mem

private theorem connected_delete_one {V E : Type} {S : Society V E} {k : ℕ}
    (v : V) (hconn : S.IsKConnected (k + 1)) : (S.deleteBarVertex v).IsKConnected k := by
  intro m hm A B hsep
  have hAB := hsep.1.1
  let W := V(S.G) ∩ ({v} : Set V)
  let A' := S.G.induce (V(A) ∪ W)
  let B₀ := S.G.induce (V(B) ∪ W)
  let B' := B₀.deleteEdges E(A')
  have hdsub : V((S.deleteBarVertex v).G) ⊆ V(S.G) := sdiff_subset
  have hA : A' ≤ S.G := induce_le (union_subset (hAB.1.vertexSet_mono.trans hdsub) inter_subset_left)
  have hB : B₀ ≤ S.G := induce_le (union_subset (hAB.2.1.vertexSet_mono.trans hdsub) inter_subset_left)
  have hAu : V(A) ∪ V(B) = V(S.G) \ {v} := hAB.2.2.1
  have hE : E(A') ∪ E(B₀) = E(S.G) := by
    refine subset_antisymm (union_subset hA.edgeSet_mono hB.edgeSet_mono) ?_
    intro e he
    obtain ⟨x, y, hxy⟩ := S.G.exists_isLink_of_mem_edgeSet he
    have hcover (u : V) (hu : u ∈ V(S.G)) (huv : u ≠ v) : u ∈ V(A) ∪ V(B) :=
      hAu.symm ▸ ⟨hu, huv⟩
    have hmem (u : V) (hu : u ∈ V(S.G)) (huv : u = v) : u ∈ W := ⟨hu, huv⟩
    by_cases hx : x = v
    · have hxW := hmem x hxy.left_mem hx
      by_cases hy : y = v
      · exact Or.inl ⟨x, y, hxy, Or.inr hxW, Or.inr (hmem y hxy.right_mem hy)⟩
      · rcases hcover y hxy.right_mem hy with hyA | hyB
        · exact Or.inl ⟨x, y, hxy, Or.inr hxW, Or.inl hyA⟩
        · exact Or.inr ⟨x, y, hxy, Or.inr hxW, Or.inl hyB⟩
    · by_cases hy : y = v
      · have hyW := hmem y hxy.right_mem hy
        rcases hcover x hxy.left_mem hx with hxA | hxB
        · exact Or.inl ⟨x, y, hxy, Or.inl hxA, Or.inr hyW⟩
        · exact Or.inr ⟨x, y, hxy, Or.inl hxB, Or.inr hyW⟩
      · have heD := ((deleteVertices_isLink S.G {v}).mpr ⟨hxy, hx, hy⟩).edge_mem
        rcases hAB.2.2.2.1.symm ▸ heD with heA | heB
        · obtain ⟨u, z, hl⟩ := A.exists_isLink_of_mem_edgeSet heA
          exact Or.inl ⟨u, z, (hl.mono hAB.1).1, Or.inl hl.left_mem, Or.inl hl.right_mem⟩
        · obtain ⟨u, z, hl⟩ := B.exists_isLink_of_mem_edgeSet heB
          exact Or.inr ⟨u, z, (hl.mono hAB.2.1).1, Or.inl hl.left_mem, Or.inl hl.right_mem⟩
  apply hconn (m + 1) (by omega) A' B'
  refine ⟨⟨⟨hA, deleteEdges_le.trans hB, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · change (V(A) ∪ W) ∪ (V(B) ∪ W) = V(S.G)
    calc
      _ = (V(A) ∪ V(B)) ∪ (W ∪ W) := by ac_rfl
      _ = V(S.G) := by
        rw [union_self, hAu]
        ext x
        by_cases hx : x = v <;> simp [W, hx]
  · change E(A') ∪ (E(B₀) \ E(A')) = E(S.G)
    rwa [union_sdiff_self]
  · exact disjoint_sdiff_right
  · intro x hx
    by_cases hxv : x = v
    · exact Or.inr ⟨S.bar_subset hx, hxv⟩
    · apply Or.inl
      apply hsep.1.2
      change x ∈ (S.Ω.restrict (S.Ω.bar \ {v}) sdiff_subset).bar
      rw [S.Ω.restrict_bar]
      exact ⟨hx, hxv⟩
  · change ((V(A) ∪ W) ∩ (V(B) ∪ W)).ncard ≤ m + 1
    rw [← inter_union_distrib_right]
    exact (ncard_union_le _ _).trans (Nat.add_le_add hsep.2.1
      ((ncard_le_ncard inter_subset_right (finite_singleton v)).trans_eq (ncard_singleton v)))
  · intro hfull
    apply hsep.2.2
    refine hAB.2.1.vertexSet_mono.antisymm ?_
    intro x hx
    have hxB : x ∈ V(B') := hfull.symm ▸ hdsub hx
    exact hxB.resolve_right (fun hxW => hx.2 hxW.2)

/-- A rural truncation after one deletion gives a rural original society
after the same deletion, provided the original was five-connected. -/
theorem rural_delete_of_rural_core_delete {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hconn : S.IsKConnected 5) (hcomp : S.IsComposition S₀ N)
    (hrural : N.IsRural) (v : V) (hcore : (S₀.deleteBarVertex v).IsRuralSociety) :
    (S.deleteBarVertex v).IsRuralSociety := by
  let D := N.G.induce (V(N.G) \ {v})
  let Ω := N.Ω.restrict (N.Ω.bar \ {v}) sdiff_subset
  let Ω₀ := N.Ω₀.restrict (N.Ω₀.bar \ {v}) sdiff_subset
  have hD : D ≤ N.G := induce_le sdiff_subset
  have hΩ : Ω.bar = N.Ω.bar \ {v} := N.Ω.restrict_bar _
  have hΩ₀ : Ω₀.bar = N.Ω₀.bar \ {v} := N.Ω₀.restrict_bar _
  let N' : Neighborhood V E := ⟨D, Ω, Ω₀, N.finite_V.subset hD.vertexSet_mono,
    N.finite_E.subset hD.edgeSet_mono, hΩ ▸ sdiff_le_sdiff_right N.bar_subset,
    hΩ₀ ▸ sdiff_le_sdiff_right N.bar₀_subset⟩
  have hbar {X : Set V} (hX : X ⊆ V(N.G)) : X \ {v} = X ∩ V(D) := by
    ext x
    exact ⟨fun h => ⟨h.1, hX h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hN' : N'.IsRural := hrural.ofSubgraph hD (hΩ.trans (hbar N.bar_subset))
    (fun _ _ _ h => ((N.Ω.isClockwise3_restrict_iff sdiff_subset).mp h).2.2.2)
    (hΩ₀.trans (hbar N.bar₀_subset))
    (fun _ _ _ h => ((N.Ω₀.isClockwise3_restrict_iff sdiff_subset).mp h).2.2.2)
  have hcomp' : (S.deleteBarVertex v).IsComposition (S₀.deleteBarVertex v) N' := by
    refine ⟨⟨separation_deleteVertices hcomp.1.1 {v}, ?_⟩, ?_, ?_, ?_⟩
    · change (S.Ω.restrict (S.Ω.bar \ {v}) sdiff_subset).bar ⊆ V(D)
      rw [S.Ω.restrict_bar]
      exact sdiff_le_sdiff_right hcomp.1.2
    · change Ω = S.Ω.restrict (S.Ω.bar \ {v}) sdiff_subset
      simp only [Ω, hcomp.2.1]
    · change Ω₀ = S₀.Ω.restrict (S₀.Ω.bar \ {v}) sdiff_subset
      simp only [Ω₀, hcomp.2.2.1]
    · change (S₀.Ω.restrict (S₀.Ω.bar \ {v}) sdiff_subset).bar =
        (V(S₀.G) \ {v}) ∩ (V(N.G) \ {v})
      rw [S₀.Ω.restrict_bar, hcomp.2.2.2]
      ext x
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩
  exact rural_of_rural_core (connected_delete_one v hconn) hcomp' hN' hcore

end Paper2.ExtLinkages
