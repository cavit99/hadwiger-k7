module

public import Paper2.ExtKNTW18Nest.AnnularMaximisation
import Paper2.ExtKNTW18Nest.AnnularBankOrder
import Paper2.ExtKNTW18Nest.AnnularBridge
import Paper2.ExtKNTW18Nest.AnnularStrictOrder
import Paper2.ExtKNTW18Nest.EarOrder
import Paper2.ExtKNTW18Nest.TightNest

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}
variable {P : Presentation N} {s d : ℕ} {C : Fin s → Graph V E}
variable {R : Fin s → Set EuclideanPlane} {W : WeightedCut S U P C R d} {i : Fin s}

local notation "ι" => (OnePoint.some : EuclideanPlane → OnePoint EuclideanPlane)

/-- The ordinary and sphere drawings of the stripped shell at the
first missing ring. The old and new marked sets carry their original
clockwise charts. -/
structure CompatibleAnnularShell (W : WeightedCut S U P C R d) (i : Fin s) where
  comp : S.IsComposition U N
  nest : N.IsNest P C
  ringDisc : ∀ j, IsClosedDisc (R j)
  ringBd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j)
  nested : ∀ j k, j < k → R j ⊆ interior (R k)
  subdisc : W.disc ⊆ R i
  outer : R i ⊆ P.Δ
  noRingEdge : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc
  long : 2 * d + 1 < V(C i).ncard
  shell : Graph V E
  shell_le_graph : shell ≤ N.G
  shell_le_core : shell ≤ coreInDisc S U P (R i)
  ring_le_core : C i ≤ coreInDisc S U P (R i)
  ring_vertices : V(C i) ⊆ V(shell)
  core_eq : subgraphUnion (coreInDisc S U P (R i))
    (subgraphUnion (coreInDisc S U P (R i)) (coreInDisc S U P W.disc) (C i)) shell =
    coreInDisc S U P (R i)
  interface : V(coreInDisc S U P W.disc) ∩ V(shell) = W.Ω.bar
  drawing : GraphDrawing shell (OnePoint EuclideanPlane)
  drawing_points : ∀ v : V(shell), (drawing.iso.vertexEquiv v).1 = ι (vertexPt P.Γ v.1)
  drawing_U : drawing.drawing.U = ι '' graphDrawingSubgraphU P.Γ shell
  source_shell : graphDrawingSubgraphU P.Γ shell ⊆ R i \ interior W.disc
  source_old_edges : Disjoint E(shell) E(coreInDisc S U P W.disc)
  source_ring_edges : Disjoint E(shell) E(C i)
  oldDisc : IsClosedDisc (ι '' W.disc)
  newDisc : IsClosedDisc (ι '' R i)
  oldBd : discBd (ι '' W.disc) = ι '' discBd W.disc
  newBd : discBd (ι '' R i) = ι '' discBd (R i)
  oldOff : Disjoint (discInt (ι '' W.disc)) drawing.drawing.U
  oldNormal : drawing.drawing.IsNormal (discBd (ι '' W.disc))
  newNormal : drawing.drawing.IsNormal (discBd (ι '' R i))
  ringOrder : CyclicPerm V
  ringChart : Circle ≃ₜ subBd (R i)
  ringClock : IsClockwiseDiscHomeo (R i) ringChart
  ringOrder_Bd : ringOrder.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (R i)}
  ring_agrees : DrawingAgreesWithOArcHomeo P.Γ ringOrder (subBd (R i)) ringChart
  noChord : ∀ {Q : Graph V E} {u v : V}, IsGraphPathWithEnds shell Q u v → u ≠ v →
    u ∈ V(C i) → v ∈ V(C i) →
    V(Q) ⊆ (V(shell) \ (W.Ω.bar ∪ V(C i))) ∪ {u, v} → False

theorem CompatibleAnnularShell.old_bank_in_shell (A : CompatibleAnnularShell W i) : W.Ω.bar ⊆ V(A.shell) :=
  A.interface.symm ▸ inter_subset_right

theorem CompatibleAnnularShell.ring_order_vertices (A : CompatibleAnnularShell W i) :
    A.ringOrder.bar = V(C i) :=
  A.ringOrder_Bd.trans (circuit_frontier_vertices P (A.nest.1 i).1 (A.ringDisc i) (A.ringBd i))

/-- Tightness gives the chord exclusion for the transported shell. -/
theorem exists_compatible_annular_shell (hcomp : S.IsComposition U N)
    (hinner : IsClosedDisc P.Δ₀) (hC : N.IsNest P C)
    (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hcontain : ∀ j, P.Δ₀ ⊆ R j ∧ R j ⊆ P.Δ)
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (htight : ∀ (Q : Graph V E) (B : Set EuclideanPlane), IsGraphCircuit N.G Q →
      IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ Q →
      P.Δ₀ ⊆ B → B ⊆ R i → (∀ j < i, R j ⊆ interior B) → B = R i)
    (hprior : ∀ j < i, R j ⊆ W.disc) (hDR : W.disc ⊆ R i)
    (hno : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc)
    (hlong : 2 * d + 1 < V(C i).ncard) :
    Nonempty (CompatibleAnnularShell W i) := by
  obtain ⟨_, hB, hBG, hCB, _, hCG, hU, hBV, hinterface, hband, hold, hring, hopen⟩ :=
    annular_shell_without_bank_edges hcomp P hinner W.closedDisc (hR i) hDR W.inner W.normal
      (hC.1 i).1 (hbd i)
  obtain ⟨M, hMU, hMpt, hD, hbD, hR', hbR, hDoff, hnD, hnR⟩ :=
    annular_shell_on_sphere P.Γ hB W.closedDisc (hR i) hband hopen
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo (hR i)
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order P.Γ N.finite_V (hR i) φ
  refine ⟨⟨hcomp, hC, hR, hbd, hnest, hDR, (hcontain i).2, hno, hlong, _, hB, hBG, hCG,
    hBV.symm ▸ hCB.vertexSet_mono, hU, hinterface.trans W.boundary.symm, M, hMpt, hMU, hband,
    hold, hring, hD, hR', hbD, hbR, hDoff, hnD, hnR, Ω, φ, hφ, hΩ, hag, ?_⟩⟩
  intro Q u v hQ hne hu hv hQV
  refine no_chord_in_stripped_annular_shell P.Γ W.closedDisc hB hband hring hopen
    (fun v hv hz => W.boundary.symm ▸ ⟨hB.vertexSet_mono hv, fun y hy =>
      (mem_vertexSet_iff P.Γ (hB.vertexSet_mono hv)).mp hy ▸ hz⟩) ?_ hQ hne hu hv hQV
  exact no_internal_chord_avoiding_cut P hinner hR (fun j => (hcontain j).1) hnest
    (hC.1 i) (hbd i) htight W.inner hprior

theorem CompatibleAnnularShell.old_marked (A : CompatibleAnnularShell W i) :
    discBd (ι '' W.disc) ∩ A.drawing.drawing.V = (fun v => ι (vertexPt P.Γ v)) '' W.Ω.bar :=
  annular_bank_marked_vertices P.Γ A.shell_le_graph A.drawing A.drawing_points W.closedDisc W.boundary
    A.old_bank_in_shell A.oldBd

theorem CompatibleAnnularShell.ring_marked (A : CompatibleAnnularShell W i) :
    discBd (ι '' R i) ∩ A.drawing.drawing.V = (fun v => ι (vertexPt P.Γ v)) '' A.ringOrder.bar :=
  annular_bank_marked_vertices P.Γ A.shell_le_graph A.drawing A.drawing_points (A.ringDisc i)
    A.ringOrder_Bd (A.ring_order_vertices.symm ▸ A.ring_vertices) A.newBd

theorem CompatibleAnnularShell.old_le_new_core (A : CompatibleAnnularShell W i) :
    coreInDisc S U P W.disc ≤ coreInDisc S U P (R i) :=
  coreInDisc_mono A.comp P W.closedDisc.isCompact.isClosed (A.ringDisc i).isCompact.isClosed A.subdisc

theorem CompatibleAnnularShell.finite_core (A : CompatibleAnnularShell W i) :
    V(coreInDisc S U P (R i)).Finite :=
  S.finite_V.subset (coreInDisc_le A.comp P _).vertexSet_mono

theorem CompatibleAnnularShell.ring_long_order (A : CompatibleAnnularShell W i) (hd : 1 ≤ d)
    {q : ℕ} {r : Fin (q + 1) → V} (hr : Function.Injective r) (hrR : range r = A.ringOrder.bar) :
    1 < q := by
  have h := ncard_range_of_injective hr
  rw [hrR, A.ring_order_vertices] at h
  simp only [Nat.card_fin] at h
  have hl := A.long
  omega

theorem annular_coordinate_range {X : Type} {m : ℕ} {J : Set V}
    (t : Fin (m + 1) → V) (ht : range t = J) (g ν : V → X)
    (hg : ∀ v ∈ J, g v = ν v) : range (g ∘ t) = ν '' J := by
  rw [range_comp, ht]
  exact image_congr hg

/-- All boundary labels of an opened drawing can be read on its two
original bank charts. -/
theorem annular_order_projects {X : Type} {p q : ℕ} {D : Set X}
    (s : Fin (p + 1) → X) (r : Fin (q + 1) → X)
    (h : D = range s ∪ range r) : range s ⊆ D ∧ range r ⊆ D :=
  ⟨h.symm ▸ subset_union_left, h.symm ▸ subset_union_right⟩

end Paper2.ExtKNTW18Nest
