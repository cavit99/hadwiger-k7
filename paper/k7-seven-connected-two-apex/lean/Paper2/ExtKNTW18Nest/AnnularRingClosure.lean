module

public import Paper2.ExtKNTW18Nest.AnnularShell
import Paper2.ExtKNTW18Nest.EarOrder
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type}

/-- The shell with the non-wrapping edges of its outer ring, and with
the full ring. Every added edge of the open band has an ordinary
consecutive pair of ends. Closing the band adds only edges across
the cyclic gap. -/
structure AnnularRingClosure (G A B : Graph V E) {q : ℕ}
    (r : Fin (q + 1) → V) where
  ringPath : Graph V E
  openBand : Graph V E
  closedBand : Graph V E
  shell_le_openBand : B ≤ openBand
  ringPath_le_openBand : ringPath ≤ openBand
  open_union : subgraphUnion openBand B ringPath = openBand
  open_le_closed : openBand ≤ closedBand
  closed_le_core : closedBand ≤ G
  core_union : subgraphUnion G A closedBand = G
  open_vertices : V(openBand) = V(B)
  closed_vertices : V(closedBand) = V(B)
  ringPath_link : ∀ e ∈ E(ringPath), ∃ j k : Fin (q + 1),
    j.val + 1 = k.val ∧ ringPath.IsLink e (r j) (r k)
  wrap_inc : ∀ e ∈ E(closedBand) \ E(openBand), ∀ v, closedBand.Inc e v →
    v = r (Fin.last q) ∨ v = r 0

/-- Restoring ring edges to a stripped shell preserves the vertex set
and its interface with the old core. The restriction deletes every
edge across the cyclic gap, including any parallel edges. -/
noncomputable def close_annular_ring {G A B C : Graph V E} (hA : A ≤ G) (hB : B ≤ G)
    (hC : C ≤ G) (hCV : V(C) ⊆ V(B)) (hG : subgraphUnion G (subgraphUnion G A C) B = G)
    {q : ℕ} (r : Fin (q + 1) → V)
    (hring : ∀ e ∈ E(C), ∃ j : Fin (q + 1), C.IsLink e (r j) (r (j + 1))) :
    AnnularRingClosure G A B r := by
  let wrap : Set E := {e | C.IsLink e (r (Fin.last q)) (r 0)}
  let P := C.restrict wrapᶜ
  let B₀ := subgraphUnion G B P
  let Bplus := subgraphUnion G B C
  have hP : P ≤ C := restrict_le
  have hPG : P ≤ G := hP.trans hC
  have hB₀ : B₀ ≤ G := subgraphUnion_le hB hPG
  have hBplus : Bplus ≤ G := subgraphUnion_le hB hC
  have hBopen : B ≤ B₀ := le_subgraphUnion_left hB hPG
  have hPopen : P ≤ B₀ := le_subgraphUnion_right hB hPG
  have hBclosed : B ≤ Bplus := le_subgraphUnion_left hB hC
  have hCclosed : C ≤ Bplus := le_subgraphUnion_right hB hC
  have hB₀closed : B₀ ≤ Bplus :=
    (Compatible.of_le_le hB₀ hBplus).le_iff.mpr
      ⟨by
        rw [vertexSet_subgraphUnion]
        exact union_subset hBclosed.vertexSet_mono (hP.trans hCclosed).vertexSet_mono,
        by
          rw [edgeSet_subgraphUnion hB hPG]
          exact union_subset hBclosed.edgeSet_mono (hP.trans hCclosed).edgeSet_mono⟩
  have hopen : subgraphUnion B₀ B P = B₀ := by
    apply (Compatible.of_le_le (subgraphUnion_le hBopen hPopen) le_rfl).ext
    · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion G]
    · rw [edgeSet_subgraphUnion hBopen hPopen, edgeSet_subgraphUnion hB hPG]
  have hcore : subgraphUnion G A Bplus = G := by
    apply (Compatible.of_le_le (subgraphUnion_le hA hBplus) le_rfl).ext
    · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion]
      have h := hG ▸ vertexSet_subgraphUnion G (subgraphUnion G A C) B
      rw [vertexSet_subgraphUnion] at h
      simpa only [union_assoc, union_comm V(B) V(C)] using h.symm
    · rw [edgeSet_subgraphUnion hA hBplus, edgeSet_subgraphUnion hB hC]
      have h := hG ▸ edgeSet_subgraphUnion (subgraphUnion_le hA hC) hB
      rw [edgeSet_subgraphUnion hA hC] at h
      simpa only [union_assoc, union_comm E(B) E(C)] using h.symm
  refine ⟨P, B₀, Bplus, hBopen, hPopen, hopen, hB₀closed, hBplus, hcore, ?_, ?_, ?_, ?_⟩
  · rw [vertexSet_subgraphUnion]
    exact union_eq_left.mpr (hP.vertexSet_mono.trans hCV)
  · rw [vertexSet_subgraphUnion, union_eq_left.mpr hCV]
  · intro e he
    have heP : e ∈ E(C) ∩ wrapᶜ := edgeSet_restrict C wrapᶜ ▸ he
    obtain ⟨j, hj⟩ := hring e heP.1
    have hjlast : j ≠ Fin.last q := by
      intro h
      exact heP.2 (by simpa only [wrap, mem_ofPred_eq, h, Fin.last_add_one] using hj)
    have hnext : j.val + 1 < q + 1 := by
      have hjlt := lt_of_le_of_ne (Fin.le_last j) hjlast
      rw [Fin.lt_def, Fin.val_last] at hjlt
      omega
    exact ⟨j, j + 1, (Fin.val_add_one_of_lt' hnext).symm, (hP.isLink_iff he).mpr hj⟩
  · intro e he v hv
    have hnotB : e ∉ E(B) := fun h => he.2 (hBopen.edgeSet_mono h)
    have heC : e ∈ E(C) := ((edgeSet_subgraphUnion hB hC) ▸ he.1).resolve_left hnotB
    have hewrap : e ∈ wrap := by
      by_contra h
      exact he.2 (hPopen.edgeSet_mono ((edgeSet_restrict C wrapᶜ).symm ▸ ⟨heC, h⟩))
    exact (isLink_iff_inc.mp ((show C.IsLink e _ _ from hewrap).mono hCclosed)).2.2 v hv

/-- A cover of the opened shell covers every ordinary shell edge
provided the edge has a lifted incidence pair. The vertex projection
may identify the two copies of a slit foot. -/
theorem projected_shell_cover {X F : Type} {B : Graph V E} {H : Graph X F} {q : ℕ}
    (a : BoundaryArcs X q) (ha : a.CoversEdges H) (label : X → V)
    (hlift : ∀ e ∈ E(B), ∃ f x y, H.IsLink f x y ∧ B.IsLink e (label x) (label y)) :
    ∀ e ∈ E(B), ∃ i, ∀ v, B.Inc e v → ∃ x ∈ V(H), label x = v ∧ i ∈ a.slots x := by
  intro e he
  obtain ⟨f, x, y, hf, he'⟩ := hlift e he
  obtain ⟨i, hi⟩ := ha f hf.edge_mem
  refine ⟨i, fun v hv => ?_⟩
  rcases (isLink_iff_inc.mp he').2.2 v hv with h | h
  · exact ⟨x, hf.left_mem, h.symm, hi x hf.inc_left⟩
  · exact ⟨y, hf.right_mem, h.symm, hi y hf.inc_right⟩

/-- Restore non-wrapping ring edges to a projected cover of the shell.
The schedule itself stays fixed, so the restored edges do not increase
any gap load. -/
theorem AnnularRingClosure.extend_projected_cover {G A B : Graph V E} {q : ℕ}
    {r : Fin (q + 1) → V} (K : AnnularRingClosure G A B r)
    {X : Type} (a : BoundaryArcs X q) (label : X → V) (rr : Fin (q + 1) → X) {D : Set X}
    (hrr : range rr ⊆ D) (hr : ∀ i, label (rr i) = r i)
    (hpair : ∀ j k, j.val + 1 = k.val → (a.slots (rr j) ∩ a.slots (rr k)).Nonempty)
    (hcover : ∀ e ∈ E(B), ∃ i, ∀ v, B.Inc e v → ∃ x ∈ D, label x = v ∧ i ∈ a.slots x) :
    ∀ e ∈ E(K.openBand), ∃ i, ∀ v, K.openBand.Inc e v →
      ∃ x ∈ D, label x = v ∧ i ∈ a.slots x := by
  intro e he
  have hE : E(K.openBand) = E(B) ∪ E(K.ringPath) :=
    K.open_union ▸ edgeSet_subgraphUnion K.shell_le_openBand K.ringPath_le_openBand
  rcases hE ▸ he with heB | heR
  · obtain ⟨i, hi⟩ := hcover e heB
    obtain ⟨u, v, h⟩ := B.exists_isLink_of_mem_edgeSet heB
    refine ⟨i, fun w hw => hi w ?_⟩
    rcases (isLink_iff_inc.mp (h.mono K.shell_le_openBand)).2.2 w hw with rfl | rfl
    · exact h.inc_left
    · exact h.inc_right
  · obtain ⟨j, k, hjk, h⟩ := K.ringPath_link e heR
    obtain ⟨i, hi⟩ := hpair j k hjk
    refine ⟨i, fun v hv => ?_⟩
    rcases (isLink_iff_inc.mp (h.mono K.ringPath_le_openBand)).2.2 v hv with rfl | rfl
    · exact ⟨rr j, hrr (mem_range_self _), hr j, hi.1⟩
    · exact ⟨rr k, hrr (mem_range_self _), hr k, hi.2⟩

/-- In a clockwise enumeration of a drawn circuit of at least three
vertices, every edge joins a foot to its cyclic successor. -/
theorem ring_link_to_successor {G C : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    (hC : IsGraphCircuit G C) {R : Set EuclideanPlane} (hR : IsClosedDisc R)
    (hbd : discBd R = graphDrawingSubgraphU Γ C)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd R}
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd R) φ)
    {q : ℕ} (hq : 1 < q) (r : Fin (q + 1) → V) (hr : Function.Injective r)
    (hrC : range r = V(C)) (hrΩ : range r = Ω.bar)
    (hclock : Ω.IsClockwiseSeq (List.ofFn r)) :
    ∀ e ∈ E(C), ∃ j : Fin (q + 1), C.IsLink e (r j) (r (j + 1)) := by
  have hrV (j : Fin (q + 1)) : r j ∈ V(C) := hrC ▸ mem_range_self j
  let j₁ : Fin (q + 1) := ⟨1, by omega⟩
  obtain ⟨P, Q, hPC, hQC, hP, hQ, _, _, _, _, hPQ⟩ :=
    hC.exists_two_paths (hrV 0) (hrV j₁) (hr.ne (by
      intro h
      have := congrArg Fin.val h
      simp [j₁] at this))
  have hF : IsClosed (subBd R) := by
    rw [subBd_eq_discBd_plane hR, ← frontier_eq_discBd_plane hR]
    exact isClosed_frontier
  intro e he
  obtain ⟨u, v, huv⟩ := C.exists_isLink_of_mem_edgeSet he
  obtain ⟨j, rfl⟩ := hrC.symm ▸ huv.left_mem
  obtain ⟨k, rfl⟩ := hrC.symm ▸ huv.right_mem
  have heG := huv.mono hC.1
  have hjk : j ≠ k := by
    intro h
    subst k
    have hE : E(C) = E(P) ∪ E(Q) :=
      hPQ ▸ edgeSet_subgraphUnion (hPC.trans hC.1) (hQC.trans hC.1)
    rcases hE ▸ he with heP | heQ
    · exact hP.not_isLoopAt heP (r j) heG
    · exact hQ.not_isLoopAt heQ (r j) heG
  have heF : graphDrawingEdgeSet Γ e ⊆ subBd R := by
    rw [subBd_eq_discBd_plane hR, hbd]
    exact graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he
  rcases frontier_link_consecutive Γ hF hag r hr (fun j => hC.1.vertexSet_mono (hrV j))
      hrΩ hclock hjk heG heF with h | h
  · exact ⟨j, h.symm ▸ huv⟩
  · exact ⟨k, h.symm ▸ huv.symm⟩

end Paper2.ExtKNTW18Nest
