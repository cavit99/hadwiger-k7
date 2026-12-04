module

public import Paper2.ExtKNTW18Nest.EarBoundary
public import Paper2.ExtKNTW18Nest.WeightedCut
import Paper2.ExtKNTW18Nest.BandSchedule
import Paper2.ExtKNTW18Nest.EarOrder
import Paper2.ExtKNTW18Nest.EarSchedule
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section11b
import GraphMinor.GM16.ProperBridgeIntersections

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- In the band between a normal cut and a tight ring, a bridge of the
inside graph together with the ring can attach to at most one new ring
vertex. Old feet where the two boundaries meet remain unrestricted. -/
theorem annular_bridge_has_at_most_one_new_foot {G : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    {D R : Set EuclideanPlane} (hD : IsClosedDisc D) (hR : IsClosedDisc R) (hn : IsNormal Γ D)
    {C H B : Graph V E} (hC : C ≤ H) (hH : V(H) = V(C) ∪ V(graphInDisc Γ D))
    (hB : GM14.IsBridge (graphInDisc Γ R) H B)
    (hconv : ∀ {P : Graph V E} {u v : V}, IsGraphPathWithEnds G P u v → u ≠ v →
      V(P) ∩ V(C) = {u, v} → Disjoint E(P) E(C) → graphDrawingSubgraphU Γ P ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ P) → False)
    {u v : V} (hu : u ∈ V(B) ∩ (V(C) \ V(graphInDisc Γ D)))
    (hv : v ∈ V(B) ∩ (V(C) \ V(graphInDisc Γ D))) : u = v := by
  by_contra huv
  obtain ⟨P, hP, hV⟩ := path_in_bridge hB
    ⟨hu.1, hC.vertexSet_mono hu.2.1⟩ ⟨hv.1, hC.vertexSet_mono hv.2.1⟩ huv
  have hPR := hP.le.trans hB.2.1
  have hPG := hPR.trans (graphInDisc_le Γ R)
  apply hconv (hP.mono (hB.2.1.trans (graphInDisc_le Γ R))) huv
  · ext w
    constructor
    · rintro ⟨hw, hwC⟩
      exact (hV hw).resolve_left (fun h => h.2 (hC.vertexSet_mono hwC))
    · rintro (rfl | rfl)
      · exact ⟨hP.left_mem, hu.2.1⟩
      · exact ⟨hP.right_mem, hv.2.1⟩
  · exact (GM16.isBridge_disjoint_edgeSet hB).mono hP.le.edgeSet_mono hC.edgeSet_mono
  · exact (graphDrawingSubgraphU_mono Γ hPR).trans (graphInDisc_drawing Γ hR.isCompact.isClosed)
  · apply disjoint_drawing_of_disjoint_inside_vertices Γ hD hn hPG
    refine Set.disjoint_left.mpr fun w hw hwI => ?_
    rcases hV hw with h | (rfl | rfl)
    · exact h.2 (hH ▸ Or.inr hwI)
    · exact hu.2.2 hwI
    · exact hv.2.2 hwI

private theorem adjacent_arc_slots {n : ℕ} (j : Fin (n + 1)) :
    arcSlots j (j + 1) = {j, j + 1} := by
  by_cases hj : j = Fin.last n
  · subst j
    rw [Fin.last_add_one, arcSlots]
    split_ifs with h
    · have he : Fin.last n = 0 := le_antisymm h (Fin.zero_le _)
      simp [he]
    · ext i
      simp only [mem_union, mem_Ici, mem_Iic, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun hi => hi.imp (fun hi => le_antisymm (Fin.le_last i) hi)
          (fun hi => le_antisymm hi (Fin.zero_le i)),
        fun hi => hi.imp (fun hi => hi.ge) (fun hi => hi.le)⟩
  · have hj' : j.val + 1 < n + 1 := by
      have hne := Fin.val_ne_of_ne hj
      have hlt := j.isLt
      rw [Fin.val_last] at hne
      omega
    have hadd := Fin.val_add_one_of_lt' hj'
    have hjle : j ≤ j + 1 := by rw [Fin.le_def, hadd]; omega
    rw [arcSlots, ite_eq_left hjle]
    ext i
    simp only [mem_Icc, Fin.le_def, hadd, mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
    omega

/-- If all bridges from the old core to the new ring use a single new
foot, the entire old core fits at that foot. Bridges meeting only the
new ring fit at their unique foot. The only charged gaps are those
needed for the edges of the ring, and adjacent bags share at most
their two distinguished ring feet. -/
theorem arcs_for_ring_with_one_through_foot
    {G A C : Graph V E} (hA : A ≤ G) (hC : C ≤ G)
    (hdis : Disjoint V(A) V(C)) {n : ℕ} (r : Fin (n + 1) → V)
    (hr : Function.Injective r) (hrC : range r = V(C))
    (hadj : ∀ e u v, C.IsLink e u v →
      ∃ j : Fin (n + 1), (u = r j ∧ v = r (j + 1)) ∨ (v = r j ∧ u = r (j + 1)))
    (hone : ∀ B, GM14.IsBridge G (subgraphUnion G A C) B →
      (V(B) ∩ V(C)).Subsingleton)
    (hthrough : ∀ B, GM14.IsBridge G (subgraphUnion G A C) B →
      (V(B) ∩ V(A)).Nonempty → V(B) ∩ V(C) ⊆ {r 0}) :
    ∃ a : BoundaryArcs V n, a.CoversEdges G ∧
      (∀ j, j ∈ a.slots (r j)) ∧
      (∀ j, a.traversers V(G) j ⊆ {r j}) ∧
      ∀ j, j ≠ j + 1 →
        {v ∈ V(G) | j ∈ a.slots v ∧ j + 1 ∈ a.slots v} ⊆ {r j, r (j + 1)} := by
  classical
  let H := subgraphUnion G A C
  have hH : H ≤ G := subgraphUnion_le hA hC
  have hHV : V(H) = V(A) ∪ V(C) := vertexSet_subgraphUnion G A C
  have hHE : E(H) = E(A) ∪ E(C) := edgeSet_subgraphUnion hA hC
  let index := Function.invFun r
  have hidx (j : Fin (n + 1)) : index (r j) = j := Function.leftInverse_invFun hr j
  let port (B : Graph V E) : Fin (n + 1) :=
    if h : (V(B) ∩ V(C)).Nonempty then index h.some else 0
  have hport {B : Graph V E} (hB : GM14.IsBridge G H B) {v : V} (hv : v ∈ V(B) ∩ V(C)) :
      port B = index v := by
    dsimp only [port]
    rw [dite_eq_left (show (V(B) ∩ V(C)).Nonempty from ⟨v, hv⟩),
      hone B hB (Set.Nonempty.some_mem _) hv]
  have hport₀ {B : Graph V E} (hB : GM14.IsBridge G H B) (hBA : (V(B) ∩ V(A)).Nonempty) :
      port B = 0 := by
    by_cases h : (V(B) ∩ V(C)).Nonempty
    · obtain ⟨v, hv⟩ := h
      rw [hport hB hv, show v = r 0 from hthrough B hB hBA hv, hidx]
    · exact dite_eq_right h
  let home (v : V) : Fin (n + 1) :=
    if v ∈ V(C) then index v
    else if v ∈ V(A) then 0
    else if h : ∃ B, GM14.IsBridge G H B ∧ v ∈ V(B) then port h.choose else 0
  have hhome {B : Graph V E} (hB : GM14.IsBridge G H B) {v : V} (hv : v ∈ V(B)) :
      home v = port B := by
    by_cases hvC : v ∈ V(C)
    · simp only [home, ite_eq_left hvC, hport hB ⟨hv, hvC⟩]
    by_cases hvA : v ∈ V(A)
    · simp only [home, ite_eq_right hvC, ite_eq_left hvA, hport₀ hB ⟨v, hv, hvA⟩]
    have hvH : v ∉ V(H) := hHV ▸ fun h => h.elim hvA hvC
    have hx : ∃ J, GM14.IsBridge G H J ∧ v ∈ V(J) := ⟨B, hB, hv⟩
    simp only [home, ite_eq_right hvC, ite_eq_right hvA, dite_eq_left hx]
    have he := (GM16.isBridge_vertexSet_eq_of_inter hx.choose_spec.1 hB).1 _ ⟨hx.choose_spec.2, hv⟩ hvH
    simp only [port, he]
  let a : BoundaryArcs V n := ⟨home, fun v => if v ∈ V(C) then home v + 1 else home v⟩
  have hstart (v : V) : home v ∈ a.slots v := by
    change a.first v ∈ arcSlots (a.first v) (a.last v)
    rw [arcSlots]
    by_cases h : a.first v ≤ a.last v
    · rw [ite_eq_left h]
      exact ⟨le_rfl, h⟩
    · rw [ite_eq_right h]
      exact Or.inl (mem_Ici.mpr le_rfl)
  have hroot (j : Fin (n + 1)) : home (r j) = j := by
    simp only [home, ite_eq_left (hrC ▸ mem_range_self j), hidx]
  have hlast (j : Fin (n + 1)) : a.last (r j) = j + 1 := by
    change (if r j ∈ V(C) then home (r j) + 1 else home (r j)) = j + 1
    rw [ite_eq_left (hrC ▸ mem_range_self j), hroot]
  have hend (j : Fin (n + 1)) : j + 1 ∈ a.slots (r j) := by
    change j + 1 ∈ arcSlots (home (r j)) (a.last (r j))
    rw [hroot, hlast, arcSlots]
    split_ifs with h
    · exact ⟨h, le_rfl⟩
    · exact Or.inr (mem_Iic.mpr le_rfl)
  have hvSub {J : Graph V E} (hJ : J ≤ G) {e : E} (heJ : e ∈ E(J)) {v : V}
      (hv : G.Inc e v) : v ∈ V(J) := by
    obtain ⟨u, w, huw⟩ := J.exists_isLink_of_mem_edgeSet heJ
    rcases (isLink_iff_inc.mp (huw.mono hJ)).2.2 _ hv with rfl | rfl
    · exact huw.left_mem
    · exact huw.right_mem
  refine ⟨a, ?_, fun j => by simpa only [hroot] using hstart (r j), ?_, ?_⟩
  · intro e he
    by_cases heH : e ∈ E(H)
    · rcases hHE ▸ heH with heA | heC
      · refine ⟨0, fun v hv => ?_⟩
        have hvA := hvSub hA heA hv
        have hvC : v ∉ V(C) := Set.disjoint_left.mp hdis hvA
        simpa only [home, ite_eq_right hvC, ite_eq_left hvA] using hstart v
      · obtain ⟨u, v, huv⟩ := C.exists_isLink_of_mem_edgeSet heC
        obtain ⟨j, h | h⟩ := hadj e u v huv
        · refine ⟨j + 1, fun w hw => ?_⟩
          rcases (isLink_iff_inc.mp (huv.mono hC)).2.2 w hw with rfl | rfl
          · simpa only [h.1] using hend j
          · simpa only [h.2, hroot] using hstart (r (j + 1))
        · refine ⟨j + 1, fun w hw => ?_⟩
          rcases (isLink_iff_inc.mp (huv.mono hC)).2.2 w hw with rfl | rfl
          · simpa only [h.2, hroot] using hstart (r (j + 1))
          · simpa only [h.1] using hend j
    · obtain ⟨B, hB, heB⟩ := GM16.exists_bridge_of_mem_edgeSet hH he heH
      refine ⟨port B, fun v hv => ?_⟩
      simpa only [hhome hB (hvSub hB.2.1 heB hv)] using hstart v
  · intro i v hv
    by_cases hc : v ∈ V(C)
    · obtain ⟨j, rfl⟩ := hrC.symm ▸ hc
      have hg : i ∈ arcGaps j (j + 1) := by
        simpa only [BoundaryArcs.gaps, a, hroot, ite_eq_left (hrC ▸ mem_range_self j)] using hv.2
      have he : i = j := by
        by_cases hj : j = Fin.last n
        · subst j
          rw [Fin.last_add_one, arcGaps] at hg
          split_ifs at hg with h
          · exact False.elim ((not_lt_of_ge (Fin.zero_le i)) hg.2)
          · exact hg.elim (fun hi => le_antisymm (Fin.le_last i) hi)
              (fun hi => False.elim ((not_lt_of_ge (Fin.zero_le i)) hi))
        · have hj' : j.val + 1 < n + 1 := by
            have hne := Fin.val_ne_of_ne hj
            have hlt := j.isLt
            rw [Fin.val_last] at hne
            omega
          have hadd := Fin.val_add_one_of_lt' hj'
          have hjle : j ≤ j + 1 := by rw [Fin.le_def, hadd]; omega
          rw [arcGaps, ite_eq_left hjle, mem_Ico, Fin.le_def, Fin.lt_def, hadd] at hg
          exact Fin.ext (by omega)
      simp only [he, mem_singleton_iff]
    · exact False.elim (by simpa [BoundaryArcs.gaps, a, hc, arcGaps] using hv.2)
  · intro i hi v hv
    by_cases hc : v ∈ V(C)
    · obtain ⟨j, rfl⟩ := hrC.symm ▸ hc
      have hslots : a.slots (r j) = {j, j + 1} := by
        change arcSlots (home (r j)) (a.last (r j)) = _
        rw [hroot, hlast, adjacent_arc_slots]
      rcases hslots ▸ hv.2.1 with h | h
      · exact Or.inl (congrArg r h.symm)
      · rcases hslots ▸ hv.2.2 with h' | h'
        · exact Or.inr (congrArg r h'.symm)
        · exact (hi (h.trans h'.symm)).elim
    · have hslots : a.slots v = {home v} := by
        simp [BoundaryArcs.slots, a, hc, arcSlots, Icc_self]
      have hx := hv.2
      rw [hslots, mem_singleton_iff, mem_singleton_iff] at hx
      exact (hi (hx.1.trans hx.2.symm)).elim

/-- A short circuit directly bounds the number of disjoint transactions
in the cut at its ring disc. -/
theorem weighted_cut_at_short_circuit (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    {i : Fin s} (hC : IsGraphCircuit N.G (C i)) (hR : IsClosedDisc (R i))
    (hbd : discBd (R i) = graphDrawingSubgraphU P.Γ (C i))
    (hRi : P.Δ₀ ⊆ R i) (hRo : R i ⊆ P.Δ) (hsize : V(C i).ncard ≤ 2 * d + 1) :
    ∃ W : WeightedCut S U P C R d, W.disc = R i := by
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo hR
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order P.Γ N.finite_V hR φ
  have hΩC : Ω.bar = V(C i) := by
    rw [hΩ]
    ext v
    constructor
    · rintro ⟨hv, hf⟩
      have hx := hf ((mem_vertexSet_iff P.Γ hv).mpr rfl)
      exact mem_vertexSet_of_vertexPt_mem P.Γ hC.1 hv (hbd ▸ frontier_eq_discBd_plane hR ▸ hx)
    · intro hv
      refine ⟨hC.1.vertexSet_mono hv, ?_⟩
      exact (frontier_eq_discBd_plane hR).symm ▸ hbd.symm ▸ graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv
  have hne : Ω.bar.Nonempty := by
    obtain ⟨e, he⟩ := hC.edgeSet_nonempty
    obtain ⟨a, b, hab⟩ := (C i).exists_isLink_of_mem_edgeSet he
    exact hΩC.symm ▸ ⟨a, hab.left_mem⟩
  let Empty : Fin 0 → Graph V E := Fin.elim0
  have hempty : N.IsNest P Empty :=
    ⟨fun i => i.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  have hn := normal_of_circuit_boundary P.Γ hC.1 hR hbd
  obtain ⟨T, O, hTO, hTΩ, hTV, hTE, _⟩ := nested_truncation_of_ordered_normal_disc
    hcomp P hinner hR hRi hRo hn hφ hΩ hag hempty (fun j => j.elim0)
  have hTG : T.G = coreInDisc S U P (R i) := by
    refine (Compatible.of_le_le hTO.1 (coreInDisc_le hcomp P _)).ext ?_ ?_
    · rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc]
      exact hTV
    · rw [coreInDisc, edgeSet_subgraphUnion hcomp.1.1.1 ((graphInDisc_le P.Γ _).trans hcomp.1.1.2.1),
        edgeSet_graphInDisc P.Γ hR.isCompact.isClosed]
      exact hTE
  have hdepth : T.HasLinearDecompositionOfDepthLE d := by
    apply T.theorem_8_1_proof (Or.inl (hTΩ.symm ▸ hne))
    intro F hF
    have h := twice_transaction_card_le_boundary hF
    rw [hTΩ, hΩC] at h
    omega
  obtain ⟨n | n, t, X, hX, hd⟩ := hdepth
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨j, _⟩ := hX.range_t ▸ hTΩ.symm ▸ hv
    exact Fin.elim0 j
  obtain ⟨a, b, hroot, hcover, hgap, hzero⟩ := arcs_of_linear_decomposition hX hd
  refine ⟨⟨R i, hR, hRi, hRo, hn, Ω, hΩ, φ, hφ, hag, n, t, hX.injective_t,
    hTΩ ▸ hX.range_t, hTΩ ▸ hX.clockwise_t, ⟨a, b⟩, hTG ▸ hcover, hroot, ?_⟩, rfl⟩
  intro j
  change {v ∈ V(coreInDisc S U P (R i)) | j ∈ arcGaps (a v) (b v)}.ncard ≤
    d + 2 * ringWeight P C R (R i) s(t j, t (j + 1))
  rw [← hTG]
  apply Nat.le_trans ?_ (Nat.le_add_right d _)
  by_cases hj : j = Fin.last n
  · rw [hj, hzero, ncard_empty]
    exact Nat.zero_le _
  · exact hgap (j.castPred hj)

/-- For a missing ring with at most twice the base depth plus one
vertices, the transaction bound supplies a replacement directly.
The score improves in the no-edge case, including when the two
boundaries are disjoint. -/
theorem improve_at_short_circuit_of_no_edge (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀) (hsimple : IsSimpleGraph N.G)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, IsGraphCircuit N.G (C j)) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (W : WeightedCut S U P C R d) {i : Fin s} (hRi : P.Δ₀ ⊆ R i)
    (hRo : R i ⊆ P.Δ) (hsize : V(C i).ncard ≤ 2 * d + 1)
    (hno : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i ∧
      toColex (fun j : Fin s => (ringBoundaryPairs P W.disc (R j) (C j)).ncard) <
        toColex (fun j : Fin s => (ringBoundaryPairs P W'.disc (R j) (C j)).ncard) := by
  obtain ⟨W', hW'⟩ := weighted_cut_at_short_circuit hcomp P hinner (hC i) (hR i) (hbd i) hRi hRo hsize
  obtain ⟨e, he⟩ := (hC i).edgeSet_nonempty
  obtain ⟨u, v, hlink⟩ := (C i).exists_isLink_of_mem_edgeSet he
  obtain ⟨x, hx⟩ := hinner.nonempty_discInt
  rw [← interior_eq_discInt_plane hinner] at hx
  refine ⟨W', hW', ?_⟩
  rw [hW']
  exact circuit_improves_score_of_no_edge P C R hC hR hbd hnest W.closedDisc W.normal
    ⟨x, interior_mono W.inner hx, interior_mono hRi hx⟩ hno
    (hsimple.ne_of_isLink (hlink.mono (hC i).1)) hlink

/-- A strictly enclosing tight ring can replace a cut at any ring
length if all bridges from the old core to the ring share one ring
foot. This also covers the case with no bridge between the two banks. -/
theorem improve_at_circuit_with_one_through_foot (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀) (hsimple : IsSimpleGraph N.G)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, IsGraphCircuit N.G (C j)) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (W : WeightedCut S U P C R d) {i : Fin s} (hstrict : W.disc ⊆ interior (R i))
    (hRo : R i ⊆ P.Δ) (hd : 1 ≤ d)
    (hconv : ∀ {Q : Graph V E} {u v : V}, IsGraphPathWithEnds N.G Q u v → u ≠ v →
      V(Q) ∩ V(C i) = {u, v} → Disjoint E(Q) E(C i) → graphDrawingSubgraphU P.Γ Q ⊆ R i →
      Disjoint W.disc (graphDrawingSubgraphU P.Γ Q) → False)
    {u₀ : V} (hu₀ : u₀ ∈ V(C i))
    (hthrough : ∀ B, GM14.IsBridge (coreInDisc S U P (R i))
        (subgraphUnion (coreInDisc S U P (R i)) (coreInDisc S U P W.disc) (C i)) B →
      (V(B) ∩ V(coreInDisc S U P W.disc)).Nonempty → V(B) ∩ V(C i) ⊆ {u₀}) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i ∧
      toColex (fun j : Fin s => (ringBoundaryPairs P W.disc (R j) (C j)).ncard) <
        toColex (fun j : Fin s => (ringBoundaryPairs P W'.disc (R j) (C j)).ncard) ∧
      ∀ j, j ≠ j + 1 → {v ∈ V(coreInDisc S U P W'.disc) |
        j ∈ W'.arcs.slots v ∧ j + 1 ∈ W'.arcs.slots v}.ncard ≤ 2 := by
  let A := coreInDisc S U P W.disc
  let DG := graphInDisc P.Γ W.disc
  let RG := graphInDisc P.Γ (R i)
  let G := coreInDisc S U P (R i)
  have hD : W.disc ⊆ R i := hstrict.trans interior_subset
  have hRc := (hR i).isCompact.isClosed
  have hDG := graphInDisc_le P.Γ W.disc
  have hRG := graphInDisc_le P.Γ (R i)
  have hDN := hDG.trans hcomp.1.1.2.1
  have hRN := hRG.trans hcomp.1.1.2.1
  have hU := hcomp.1.1.1
  have hUA : U.G ≤ A := le_subgraphUnion_left hU hDN
  have hDA : DG ≤ A := le_subgraphUnion_right hU hDN
  have hUG : U.G ≤ G := le_subgraphUnion_left hU hRN
  have hRG' : RG ≤ G := le_subgraphUnion_right hU hRN
  have hG := coreInDisc_le hcomp P (R i)
  have hDR : DG ≤ RG := le_graphInDisc_of_drawing P.Γ hRc hDG
    ((graphInDisc_drawing P.Γ W.closedDisc.isCompact.isClosed).trans hD)
  have hA : A ≤ G := (subgraphUnion_le_iff hU hDN hG).mpr ⟨hUG, hDR.trans hRG'⟩
  have hCR : C i ≤ RG := le_graphInDisc_of_drawing P.Γ hRc (hC i).1 (hbd i ▸ discBd_subset _)
  have hCG := hCR.trans hRG'
  have hdis : Disjoint V(A) V(C i) := by
    suffices hdisD : Disjoint V(DG) V(C i) by
      refine Set.disjoint_left.mpr fun v (h : v ∈ V(A)) hc => ?_
      rw [show V(A) = V(U.G) ∪ V(DG) from vertexSet_subgraphUnion _ _ _] at h
      apply Set.disjoint_left.mp hdisD _ hc
      rcases h with hv | hv
      · have hvN := (hC i).1.vertexSet_mono hc
        have hv' : v ∈ N.Ω₀.bar := hcomp.2.2.1.symm ▸ hcomp.2.2.2.symm ▸ ⟨hv, hvN⟩
        exact ⟨hvN, (P.mem_bd_Δ₀_iff v hvN).mpr hv' |>.trans
          ((subBd_subset_of_isClosed hinner.isCompact.isClosed).trans W.inner)⟩
      · exact hv
    refine Set.disjoint_left.mpr fun v hvD hvC => ?_
    have hx : vertexPt P.Γ v ∈ discBd (R i) := hbd i ▸ vertexPt_mem_subgraphU P.Γ hvC (hC i).1
    have hz := hstrict (hvD.2 ((mem_vertexSet_iff P.Γ hvD.1).mpr rfl))
    exact (hRc.frontier_eq ▸ (frontier_eq_discBd_plane (hR i)).symm ▸ hx).2 hz
  let H := subgraphUnion G A (C i)
  have hCG' : C i ≤ H := le_subgraphUnion_right hA hCG
  have hAG : A ≤ H := le_subgraphUnion_left hA hCG
  have hone (B : Graph V E) (hB : GM14.IsBridge G H B) : (V(B) ∩ V(C i)).Subsingleton := by
    intro u hu v hv
    by_contra huv
    obtain ⟨Q, hQ, hV⟩ := path_in_bridge hB ⟨hu.1, hCG'.vertexSet_mono hu.2⟩
      ⟨hv.1, hCG'.vertexSet_mono hv.2⟩ huv
    have hQA : Disjoint V(Q) V(A) := Set.disjoint_left.mpr fun w hw hwA => by
      rcases hV hw with h | (rfl | rfl)
      · exact h.2 (hAG.vertexSet_mono hwA)
      · exact Set.disjoint_left.mp hdis hwA hu.2
      · exact Set.disjoint_left.mp hdis hwA hv.2
    have hQG := hQ.le.trans hB.2.1
    have hQR : Q ≤ RG := by
      refine (Compatible.of_le_le (hQG.trans hG) hRN).le_iff.mpr ⟨?_, ?_⟩
      · intro v hv
        have hv' : v ∈ V(U.G) ∪ V(RG) := vertexSet_subgraphUnion _ _ _ ▸ hQG.vertexSet_mono hv
        exact hv'.resolve_left fun h => Set.disjoint_left.mp hQA hv (hUA.vertexSet_mono h)
      · intro e he
        have he' : e ∈ E(U.G) ∪ E(RG) := edgeSet_subgraphUnion hU hRN ▸ hQG.edgeSet_mono he
        refine he'.resolve_left fun heU => ?_
        obtain ⟨x, y, hxy⟩ := Q.exists_isLink_of_mem_edgeSet he
        have hxyU := (hU.isLink_iff heU).mpr (hxy.mono (hQG.trans hG))
        exact Set.disjoint_left.mp hQA hxy.left_mem (hUA.vertexSet_mono hxyU.left_mem)
    have hQN := hQR.trans hRG
    apply hconv (hQ.of_le hQN) huv _ _
      ((graphDrawingSubgraphU_mono P.Γ hQR).trans (graphInDisc_drawing P.Γ hRc))
      (disjoint_drawing_of_disjoint_inside_vertices P.Γ W.closedDisc W.normal hQN
        (hQA.mono_right hDA.vertexSet_mono))
    · ext z
      constructor
      · rintro ⟨hzQ, hzC⟩
        exact (hV hzQ).resolve_left fun h => h.2 (hCG'.vertexSet_mono hzC)
      · rintro (rfl | rfl)
        · exact ⟨hQ.left_mem, hu.2⟩
        · exact ⟨hQ.right_mem, hv.2⟩
    · exact (GM16.isBridge_disjoint_edgeSet hB).mono hQ.le.edgeSet_mono hCG'.edgeSet_mono
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo (hR i)
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order P.Γ N.finite_V (hR i) φ
  have hΩC : Ω.bar = V(C i) := by
    rw [hΩ, frontier_eq_discBd_plane (hR i), hbd i]
    exact Set.Subset.antisymm
      (fun _ h => mem_vertexSet_of_vertexPt_mem P.Γ (hC i).1 h.1 (h.2 ((mem_vertexSet_iff P.Γ h.1).mpr rfl)))
      (fun _ h => ⟨(hC i).1.vertexSet_mono h, graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ h⟩)
  obtain ⟨n, r, h₀, hr, hrr, hclock⟩ := exists_clockwise_enumeration_from Ω (hΩC.symm ▸ hu₀)
  have hrC : range r = V(C i) := hrr.trans hΩC
  have hadj (e : E) (u v : V) (he : (C i).IsLink e u v) :
      ∃ j : Fin (n + 1), (u = r j ∧ v = r (j + 1)) ∨ (v = r j ∧ u = r (j + 1)) := by
    obtain ⟨a, rfl⟩ := hrC.symm ▸ he.left_mem
    obtain ⟨b, rfl⟩ := hrC.symm ▸ he.right_mem
    have heN := he.mono (hC i).1
    have heF : graphDrawingEdgeSet P.Γ e ⊆ subBd (R i) := by
      rw [subBd_eq_discBd_plane (hR i), hbd i]
      exact graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he.edge_mem
    have hF : IsClosed (subBd (R i)) := by
      rw [subBd_eq_discBd_plane (hR i), ← frontier_eq_discBd_plane (hR i)]
      exact isClosed_frontier
    rcases frontier_link_consecutive P.Γ hF hag r hr
        (fun j => (hC i).1.vertexSet_mono (hrC ▸ mem_range_self j)) hrr hclock
        (fun h => hsimple.ne_of_isLink heN (congrArg r h)) heN heF with h | h
    · exact ⟨a, Or.inl ⟨rfl, congrArg r h.symm⟩⟩
    · exact ⟨b, Or.inr ⟨rfl, congrArg r h.symm⟩⟩
  obtain ⟨a, hcover, hroot, hgap, hadjacent⟩ := arcs_for_ring_with_one_through_foot hA hCG hdis r hr hrC hadj hone
    (fun B hB hBA => h₀.symm ▸ hthrough B hB hBA)
  obtain ⟨e, he⟩ := (hC i).edgeSet_nonempty
  obtain ⟨u, v, he'⟩ := (C i).exists_isLink_of_mem_edgeSet he
  have hRi := W.inner.trans hD
  let W' : WeightedCut S U P C R d :=
    ⟨R i, hR i, hRi, hRo, normal_of_circuit_boundary P.Γ (hC i).1 (hR i) (hbd i),
      Ω, hΩ, φ, hφ, hag, n, r, hr, hrr, hclock, a, hcover, hroot, by
      intro j
      have hle := Set.ncard_le_ncard (hgap j) (finite_singleton _)
      rw [Set.ncard_singleton] at hle
      exact hle.trans (hd.trans (Nat.le_add_right _ _))⟩
  obtain ⟨z, hz⟩ := hinner.nonempty_discInt
  rw [← interior_eq_discInt_plane hinner] at hz
  refine ⟨W', rfl, circuit_improves_score_of_no_edge P C R hC hR hbd hnest W.closedDisc W.normal
    ⟨z, interior_mono W.inner hz, interior_mono hRi hz⟩
    (fun f hf h => ?_) (hsimple.ne_of_isLink (he'.mono (hC i).1)) he', ?_⟩
  · obtain ⟨p, hp⟩ := (graphDrawingEdgeSet_mem P.Γ ((hC i).1.edgeSet_mono hf)).2.2.1.isConnected.nonempty
    have hpF : p ∈ frontier (R i) := (frontier_eq_discBd_plane (hR i)).symm ▸ hbd i ▸
      graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ hf hp
    exact (hRc.frontier_eq ▸ hpF).2 (hstrict (h hp))
  · intro j hj
    have hle := Set.ncard_le_ncard (hadjacent j hj) ((finite_singleton (r (j + 1))).insert (r j))
    rwa [Set.ncard_pair (hr.ne hj)] at hle

end Paper2.ExtKNTW18Nest
