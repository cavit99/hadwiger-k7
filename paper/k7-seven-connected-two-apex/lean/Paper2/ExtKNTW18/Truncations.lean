module

public import Paper2.ExtKNTW18.Society
import Paper2.ExtLinkages.NestedSocieties
import Paper2.ExtLinkages.NestRestriction
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section10g

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- A rural composition is a planar truncation in the paper interface. -/
theorem isPlanarTruncation_of_composition (h : S.IsComposition U N) (hr : N.IsRural) :
    IsPlanarTruncation S U N := by
  obtain ⟨⟨⟨hU, hN, hV, hE, _⟩, _⟩, hΩ, hΩ₀, hI⟩ := h
  refine ⟨hU, hN, (Compatible.of_le_le (subgraphUnion_le hU hN) le_rfl).ext ?_ ?_,
    hΩ, hΩ₀, hI.symm, hr⟩
  · rwa [vertexSet_subgraphUnion]
  · rwa [edgeSet_subgraphUnion hU hN]

/-- Assign shared edges to the neighbourhood, keeping its drawing and rings. -/
theorem IsPlanarTruncation.exists_composition (h : IsPlanarTruncation S U N) :
    ∃ U' : Society V E, S.IsComposition U' N ∧ U'.Ω = U.Ω ∧ U'.G ≤ U.G := by
  obtain ⟨hU, hN, hUnion, hΩ, hΩ₀, hI, _⟩ := h
  let U' := ExtLinkages.restrictSocietyEdges U E(N.G)ᶜ
  have hV := congrArg Graph.vertexSet hUnion
  rw [vertexSet_subgraphUnion] at hV
  have hE := congrArg Graph.edgeSet hUnion
  rw [edgeSet_subgraphUnion hU hN] at hE
  refine ⟨U', ⟨⟨⟨restrict_le.trans hU, hN, hV, ?_, ?_⟩, hΩ ▸ N.bar_subset⟩,
    hΩ, hΩ₀, hI.symm⟩, rfl, restrict_le⟩
  · change (E(U.G) \ E(N.G)) ∪ E(N.G) = E(S.G)
    rwa [sdiff_union_self]
  · exact disjoint_sdiff_left

theorem IsNestedSociety.exists_composition {s : ℕ} (h : IsNestedSociety S s) :
    ∃ U N, S.IsComposition U N ∧ N.IsRural ∧ N.HasBreadthGe s := by
  obtain ⟨U, N, ht, P, C, _, hn⟩ := h
  obtain ⟨U', hc, _, _⟩ := ht.exists_composition
  exact ⟨U', N, hc, ht.2.2.2.2.2.2, P, C, hn⟩

/-- With at least two rings, the core misses the outer boundary. -/
theorem IsNestedSociety.exists_composition_disjoint_bar {s : ℕ} (h : IsNestedSociety S s)
    (hs : 2 ≤ s) :
    ∃ U N, S.IsComposition U N ∧ N.IsRural ∧ N.HasBreadthGe s ∧ Disjoint V(U.G) S.Ω.bar := by
  obtain ⟨U, N, hc, hr, P, C, hn⟩ := h.exists_composition
  refine ⟨U, N, hc, hr, ⟨P, C, hn⟩, Set.disjoint_left.mpr ?_⟩
  intro v hvU hv
  have hvN : v ∈ N.Ω.bar := hc.2.1.symm ▸ hv
  have hv₀ : v ∈ N.Ω₀.bar := by
    rw [hc.2.2.1, hc.2.2.2]
    exact ⟨hvU, N.bar_subset hvN⟩
  exact Set.disjoint_left.mp (disjoint_bar_bar₀_of_isNest hn hs) hvN hv₀

/-- A society with every vertex on its boundary cannot contain a two-ring nest. -/
theorem IsNestedSociety.exists_vertex_off_boundary {s : ℕ} (h : IsNestedSociety S s)
    (hs : 2 ≤ s) : (V(S.G) \ S.Ω.bar).Nonempty := by
  obtain ⟨U, N, hc, _, P, C, hn⟩ := h.exists_composition
  let i : Fin s := ⟨0, by omega⟩
  let j : Fin s := ⟨1, by omega⟩
  have hd : Disjoint V(C i) N.Ω.bar := disjoint_vertexSet_bar_of_isNest_lt hn
    (show i.val < j.val by simp [i, j])
  obtain ⟨e, he⟩ := (hn.1 i).edgeSet_nonempty
  obtain ⟨v, _, hv⟩ := (C i).exists_isLink_of_mem_edgeSet he
  exact ⟨v, ((hn.1 i).1.trans hc.1.1.2.1).vertexSet_mono hv.left_mem,
    fun hb => Set.disjoint_left.mp hd hv.left_mem (hc.2.1.symm ▸ hb)⟩

/-- Each path of a cross meets every ring of a displayed nest. -/
theorem cross_meets_each_ring {P Q : Graph V E} (hcross : S.IsCross P Q)
    (hc : S.IsComposition U N) (hr : N.IsRural) {D : Presentation N}
    {s : ℕ} {C : Fin s → Graph V E} (hn : N.IsNest D C) (i : Fin s) :
    (V(P) ∩ V(C i)).Nonempty ∧ (V(Q) ∩ V(C i)).Nonempty := by
  have h := (Society.OmegaPathsCross.isCrookedTransaction_pair S hcross).1
  have enter {R : Graph V E} {a b : V} (hR : S.IsOmegaPathWithEnds R a b)
      (hmem : R ∈ ({P, Q} : Set (Graph V E))) : (V(R) ∩ V(C i)).Nonempty := by
    have hnot := forall_not_le_right_of_isCrookedTransaction hc hr h R hmem
    have hcore : (V(R) ∩ V(U.G)).Nonempty := by
      by_contra hnone
      exact hnot (IsGraphSeparation.le_left_of_disjoint (IsGraphSeparation.symm hc.1.1) hR.1.le
        (Set.disjoint_left.mpr fun x hxR hxU => hnone ⟨x, hxR, hxU⟩))
    obtain ⟨x, hxR, hxU⟩ := hcore
    obtain ⟨T, hT⟩ := hR.1.exists_split_at hxR
    obtain ⟨Y, hTR, _, ha, _, _, _⟩ := hT
    obtain ⟨c, _, d, _, F, hFT, hF⟩ :=
      (ha.mono hR.1.le).exists_isFromToPathWithEnds hR.2.2.1 hxU
    obtain ⟨z, hz, hzi⟩ := nonempty_inter_circuit_of_isFromToPath_comp hc Subset.rfl hn i
      ⟨c, d, hF⟩
    exact ⟨z, hTR.vertexSet_mono (hFT.vertexSet_mono hz), hzi⟩
  obtain ⟨_, a, b, c, d, hP, hQ, _⟩ := hcross
  exact ⟨enter hP (by simp), enter hQ (by simp)⟩

/-- In an `s`-nested society, each path of a cross has at least `s - 1` vertices
off the boundary, one on each ring strictly inside the outermost ring. -/
theorem IsNestedSociety.cross_internal_vertex_count {s : ℕ} (h : IsNestedSociety S s)
    {P Q : Graph V E} (hcross : S.IsCross P Q) :
    s - 1 ≤ (V(P) \ S.Ω.bar).ncard ∧ s - 1 ≤ (V(Q) \ S.Ω.bar).ncard := by
  classical
  by_cases hs : 2 ≤ s
  · obtain ⟨U, N, hc, hr, D, C, hn⟩ := h.exists_composition
    let k : Fin s := ⟨s - 1, by omega⟩
    let j (i : Fin (s - 1)) : Fin s := ⟨i.val, by have := i.isLt; omega⟩
    have count {R : Graph V E} (hle : R ≤ S.G)
        (hmeet : ∀ i, (V(R) ∩ V(C i)).Nonempty) : s - 1 ≤ (V(R) \ S.Ω.bar).ncard := by
      choose f hf using fun i : Fin (s - 1) => hmeet (j i)
      have hinj : Function.Injective f := by
        intro a b hab
        by_contra hne
        have hj : j a ≠ j b := fun he => hne (Fin.ext (congrArg (fun x : Fin s => x.val) he))
        exact Set.disjoint_left.mp (hn.2.1 hj) (hf a).2 (hab.symm ▸ (hf b).2)
      have hsub : range f ⊆ V(R) \ S.Ω.bar := by
        rintro _ ⟨i, rfl⟩
        have hi : j i < k := i.isLt
        have hd := disjoint_vertexSet_bar_of_isNest_lt hn hi
        exact ⟨(hf i).1, fun hb => Set.disjoint_left.mp hd (hf i).2 (hc.2.1.symm ▸ hb)⟩
      have hcard := ncard_le_ncard hsub (S.finite_V.subset (sdiff_subset.trans hle.vertexSet_mono))
      simpa only [ncard_range_of_injective hinj, Nat.card_fin] using hcard
    have hmeet i := cross_meets_each_ring hcross hc hr hn i
    obtain ⟨_, a, b, c, d, hP, hQ, _⟩ := hcross
    exact ⟨count hP.1.le (fun i => (hmeet i).1), count hQ.1.le (fun i => (hmeet i).2)⟩
  · have hz : s - 1 = 0 := by omega
    simp [hz]

/-- The edgeless graph on the boundary gives a reflexive planar truncation. -/
theorem exists_reflexive_planarTruncation (S : Society V E) :
    ∃ N₀, IsPlanarTruncation S S N₀ := by
  let H := Graph.noEdge S.Ω.bar E
  let N₀ : Neighborhood V E := ⟨H, S.Ω, S.Ω, S.Ω.finite_bar, finite_empty,
    Subset.rfl, Subset.rfl⟩
  obtain ⟨Γ, φ, hφ, hboundary, hag⟩ := exists_edgeless_presentation S.Ω (G := H) rfl rfl
  have hΔ : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl ClosedUnitDisc⟩
  have hb (v : V) (hv : v ∈ V(H)) :
      graphDrawingVertexSet Γ v ⊆ subBd ClosedUnitDisc ↔ v ∈ S.Ω.bar :=
    iff_of_true (hag.1 v hv) hv
  have hr : N₀.IsRural := by
    refine ⟨Γ, ClosedUnitDisc, ClosedUnitDisc, hΔ, Subset.rfl, ?_, hb, hb, ⟨φ, hφ, hag⟩,
      Or.inr ⟨hΔ, φ, hφ, hag⟩⟩
    rw [interior_eq_discInt_plane hΔ]
    intro x hx
    have hx' := hboundary hx
    exact ⟨GM09.subBd_subset_of_isClosed hΔ.isCompact.isClosed hx',
      fun hi => hi.2 ((subBd_eq_discBd_plane hΔ) ▸ hx')⟩
  refine ⟨N₀, isPlanarTruncation_of_composition ?_ hr⟩
  refine ⟨⟨⟨le_rfl, noEdge_le_iff.mpr S.bar_subset, union_eq_left.mpr S.bar_subset, ?_, ?_⟩,
    Subset.rfl⟩, rfl, rfl, (inter_eq_right.mpr S.bar_subset).symm⟩
  · exact union_empty _
  · exact disjoint_empty _

theorem IsPlanarTruncation.refl (_h : IsPlanarTruncation S U N) :
    ∃ N₀, IsPlanarTruncation S S N₀ :=
  exists_reflexive_planarTruncation S

theorem IsNestedSociety.refl_truncation {s : ℕ} (h : IsNestedSociety S s) :
    ∃ N, IsPlanarTruncation S S N := by
  obtain ⟨_, _, ht, _⟩ := h
  exact ht.refl

end Paper2.ExtKNTW18
