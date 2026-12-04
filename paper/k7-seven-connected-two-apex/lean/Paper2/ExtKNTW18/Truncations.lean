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

/-- Each path of a cross meets the core of a rural composition. -/
theorem cross_meets_core {P Q : Graph V E} (hcross : S.IsCross P Q)
    (hc : S.IsComposition U N) (hr : N.IsRural) :
    (V(P) ∩ V(U.G)).Nonempty ∧ (V(Q) ∩ V(U.G)).Nonempty := by
  have h := (Society.OmegaPathsCross.isCrookedTransaction_pair S hcross).1
  have enter {R : Graph V E} {a b : V} (hR : S.IsOmegaPathWithEnds R a b)
      (hmem : R ∈ ({P, Q} : Set (Graph V E))) : (V(R) ∩ V(U.G)).Nonempty := by
    by_contra hnone
    exact forall_not_le_right_of_isCrookedTransaction hc hr h R hmem
      (IsGraphSeparation.le_left_of_disjoint (IsGraphSeparation.symm hc.1.1) hR.1.le
        (Set.disjoint_left.mpr fun x hxR hxU => hnone ⟨x, hxR, hxU⟩))
  obtain ⟨_, a, b, c, d, hP, hQ, _⟩ := hcross
  exact ⟨enter hP (by simp), enter hQ (by simp)⟩

/-- A cross in a rural composition of breadth seven can be rerouted to have
all its boundary vertices in any linked set of at least twelve outer roots. -/
theorem cross_with_boundary_in_linked_set {P Q : Graph V E} (hcross : S.IsCross P Q)
    (hc : S.IsComposition U N) (hn : N.HasBreadthGe 7)
    {X : Set V} (hX : N.IsLinked X) (hcard : 12 ≤ X.ncard) :
    ∃ A B, S.IsCross A B ∧ (V(A) ∪ V(B)) ∩ S.Ω.bar ⊆ X := by
  classical
  have hne : P ≠ Q := by
    obtain ⟨hdis, a, b, c, d, hp, hq, ho⟩ := hcross
    intro he
    exact Set.disjoint_left.mp hdis hp.1.left_mem (he ▸ hp.1.left_mem)
  obtain ⟨R, hR, hsize, hend, hclean⟩ := theorem_10_4_proof (p := 2)
    (by decide) (by decide) hn hX hcard hc
    (Society.OmegaPathsCross.isCrookedTransaction_pair S hcross).1 (by rw [ncard_pair hne])
  have hfinite : R.Finite := by
    by_contra hinf
    rw [Set.Infinite.ncard hinf] at hsize
    omega
  obtain ⟨A, hA, B, hB, hAB, hpair⟩ := S.exists_crooked_pair_of_nonempty hR
    ((ncard_pos hfinite).mp (by omega))
  obtain ⟨_, _, hfence⟩ := hpair.1
  obtain ⟨a, b, ha⟩ := hfence.1.1 A (by simp)
  obtain ⟨c, d, hb⟩ := hfence.1.1 B (by simp)
  have hdis := hfence.1.2 (show A ∈ ({A, B} : Set (Graph V E)) by simp)
    (show B ∈ ({A, B} : Set (Graph V E)) by simp) hAB
  have ends : S.transactionEnds ({A, B} : Set (Graph V E)) ⊆ {a, b, c, d} := by
    rintro w ⟨L, rfl | rfl, t, h⟩
    · rcases h.ends_eq S ha with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
    · rcases h.ends_eq S hb with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
  have side {v w : V} (hvw : ¬ Disjoint (S.Ω.interval v w)
      (S.transactionEnds ({A, B} : Set (Graph V E)))) (ha' : a ∉ S.Ω.interval v w)
      (hb' : b ∉ S.Ω.interval v w) : c ∈ S.Ω.interval v w ∨ d ∈ S.Ω.interval v w := by
    obtain ⟨t, ht, he⟩ := Set.not_disjoint_iff.mp hvw
    have hs : t = a ∨ t = b ∨ t = c ∨ t = d := by simpa using ends he
    rcases hs with rfl | rfl | rfl | rfl
    · exact (ha' ht).elim
    · exact (hb' ht).elim
    · exact Or.inl ht
    · exact Or.inr ht
  have hnper := hpair.2 A (by simp)
  have hs₁ := side (fun hd => hnper ⟨by simp, a, b, ha, Or.inl hd⟩)
    (fun h => h.1.2 (Or.inl rfl)) (fun h => h.1.2 (Or.inr rfl))
  have hs₂ := side (fun hd => hnper ⟨by simp, a, b, ha, Or.inr hd⟩)
    (fun h => h.1.2 (Or.inr rfl)) (fun h => h.1.2 (Or.inl rfl))
  have hs := Set.disjoint_left.mp (S.Ω.disjoint_interval_swap a b)
  have horder : S.Ω.Crosses a b c d := S.Ω.crosses_iff_interval.mpr (by
    rcases hs₁ with h₁ | h₁ <;> rcases hs₂ with h₂ | h₂
    · exact (hs h₁ h₂).elim
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact (hs h₁ h₂).elim)
  have includePath {L : Graph V E} {u v : V} (hL : L ∈ R) (hp : S.IsOmegaPathWithEnds L u v) :
      V(L) ∩ S.Ω.bar ⊆ X := by
    rintro z ⟨hz, hzbar⟩
    by_cases hz' : z ∈ ({u, v} : Set V)
    · rcases hz' with rfl | rfl
      · exact hend (hp.mem_transactionEnds_left S hL)
      · exact hend (hp.mem_transactionEnds_right S hL)
    · have hd := hclean L hL
      rw [hp.1.pathInternalVerts_eq] at hd
      exact (Set.disjoint_left.mp hd ⟨hz, hz'⟩ hzbar).elim
  refine ⟨A, B, ⟨hdis, a, b, c, d, ha, hb, horder⟩, ?_⟩
  rw [union_inter_distrib_right]
  exact union_subset (includePath hA ha) (includePath hB hb)

/-- Each path of a cross meets every ring of a displayed nest. -/
theorem cross_meets_each_ring {P Q : Graph V E} (hcross : S.IsCross P Q)
    (hc : S.IsComposition U N) (hr : N.IsRural) {D : Presentation N}
    {s : ℕ} {C : Fin s → Graph V E} (hn : N.IsNest D C) (i : Fin s) :
    (V(P) ∩ V(C i)).Nonempty ∧ (V(Q) ∩ V(C i)).Nonempty := by
  have enter {R : Graph V E} {a b : V} (hR : S.IsOmegaPathWithEnds R a b)
      (hcore : (V(R) ∩ V(U.G)).Nonempty) : (V(R) ∩ V(C i)).Nonempty := by
    obtain ⟨x, hxR, hxU⟩ := hcore
    obtain ⟨T, hT⟩ := hR.1.exists_split_at hxR
    obtain ⟨Y, hTR, _, ha, _, _, _⟩ := hT
    obtain ⟨c, _, d, _, F, hFT, hF⟩ :=
      (ha.mono hR.1.le).exists_isFromToPathWithEnds hR.2.2.1 hxU
    obtain ⟨z, hz, hzi⟩ := nonempty_inter_circuit_of_isFromToPath_comp hc Subset.rfl hn i
      ⟨c, d, hF⟩
    exact ⟨z, hTR.vertexSet_mono (hFT.vertexSet_mono hz), hzi⟩
  obtain ⟨hPc, hQc⟩ := cross_meets_core hcross hc hr
  obtain ⟨_, a, b, c, d, hP, hQ, _⟩ := hcross
  exact ⟨enter hP hPc, enter hQ hQc⟩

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
