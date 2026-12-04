module

public import Paper2.HighTangle.ReceiverCut
public import Paper2.HighTangle.WheelCleanAnnulus
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- In a clean surviving disc, the plane portion after deleting the
remaining major apex keeps every host edge at a strict interior vertex,
including when the other major apex has been cleared. The boundary
walk and the portion retain their literal host labels. -/
theorem SphericalCut.literal_receiver_disc (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (a : Fin n) (ha : a ∈ cut.major)
    (cleared : ∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅)
    {Δ : Set SphereSpace} (hΔ : IsClosedDisc Δ) (outside : Δᶜ.Nonempty)
    (clean : ∀ p ∈ C.designated, Disjoint Δ p)
    {z : cut.coreVertices} (P : cut.coreGraph.Walk z z) (hP : P.IsCycle)
    (front : frontier Δ = cut.coreDrawing.walkTrace P) :
    ∃ (f : cut.coreVertices ↪ ↥({a}ᶜ : Set (Fin n))) (L : LiteralPlaneDisc cut.coreDrawing f Δ)
      (R : L.graph.Walk (f z) (f z)), let rim := {x | x ∈ R.support.dropLast}
      let I := strictCycleVertices L.drawing R.support.dropLast
      (∀ x, (f x).val = x.val) ∧ R.IsCycle ∧
      L.drawing.cycleImage R.support.dropLast = L.chart ⁻¹' frontier Δ ∧
      L.vertices = I ∪ rim ∧ Disjoint I rim ∧ L.graph ≤ delete G {a} ∧
      (∀ x ∈ I, ∀ y, (delete G {a}).Adj x y → y ∈ L.vertices ∧ L.graph.Adj x y) ∧
      (∀ x, x ∈ I ↔ ∃ u, f u = x ∧ cut.coreDrawing.vertexPoint u ∈ interior Δ) ∧
      (∀ x, x ∈ rim ↔ ∃ u, f u = x ∧ cut.coreDrawing.vertexPoint u ∈ frontier Δ) := by
  classical
  let f : cut.coreVertices ↪ ↥({a}ᶜ : Set (Fin n)) := ⟨fun x => ⟨x.val, fun hx =>
    (disjoint_left.1 cut.disjoint) (cut.original_apices (cut.major_original
      ((mem_singleton_iff.1 hx).symm ▸ ha))) (cut.core_subset x.2)⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun v : ↥({a}ᶜ : Set (Fin n)) => v.val) eq)⟩
  let _ : Nonempty cut.coreVertices := cut.connected.nonempty
  obtain ⟨L⟩ := literal_plane_disc cut.coreDrawing f hΔ outside
  have trace : cut.coreDrawing.walkTrace P ⊆ Δ := front ▸ hΔ.isClosed.frontier_subset
  let R := L.liftWalk P trace
  have hR := L.liftWalk_isCycle P trace hP
  have hRpos : ∀ x ∈ R.support.dropLast, x ∈ L.vertices :=
    fun _ hx => L.liftWalk_vertices P trace (List.mem_of_mem_dropLast hx)
  have hRlist := cycle_list_of_walk R hR
  let rim := {x | x ∈ R.support.dropLast}
  let I := strictCycleVertices L.drawing R.support.dropLast
  have drawR : L.drawing.cycleImage R.support.dropLast = L.chart ⁻¹' frontier Δ := by
    rw [front]
    exact L.liftWalk_cycle_image P trace hP
  have locateR {x} (hx : x ∈ L.vertices) :
      x ∈ rim ↔ L.chart (L.drawing.pt x) ∈ frontier Δ := by
    change x ∈ R.support.dropLast ↔ L.drawing.pt x ∈ L.chart ⁻¹' frontier Δ
    rw [← drawR]
    constructor
    · exact L.drawing.pt_mem_cycleImage hRlist hRpos
    · intro hpoint
      obtain ⟨⟨u, v⟩, h, hline⟩ := mem_iUnion₂.1 hpoint
      have hu := (List.of_mem_zip h).1
      have hv := List.mem_rotate.1 (List.of_mem_zip h).2
      exact (L.drawing.avoid u (hRpos u hu) v (hRpos v hv) (hRlist.2.2 (u, v) h) x hx
        hline).elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  have locateI {x} : x ∈ I ↔ x ∈ L.vertices ∧ L.chart (L.drawing.pt x) ∈ interior Δ := by
    change (x ∈ L.vertices ∧ L.drawing.pt x ∈ Surface.inner
      (L.drawing.cycleImage R.support.dropLast)) ↔ _
    rw [(L.liftWalk_cycle_domains P trace hP hΔ Subset.rfl front).2.2]
    rfl
  have hpart : L.vertices = I ∪ rim := by
    refine subset_antisymm ?_ (union_subset (fun _ hx => (locateI.1 hx).1) hRpos)
    intro x hx
    by_cases hi : L.chart (L.drawing.pt x) ∈ interior Δ
    · exact Or.inl (locateI.2 ⟨hx, hi⟩)
    · have hc : L.chart (L.drawing.pt x) ∈ Δ :=
        L.drawing_inside (L.drawing.pt_mem_U hx)
      exact Or.inr ((locateR hx).2 ⟨hΔ.isClosed.closure_eq.symm ▸ hc, hi⟩)
  have hIR : Disjoint I rim := disjoint_left.2 fun _ hi hr =>
    ((locateR (hRpos _ hr)).1 hr).2 (locateI.1 hi).2
  have host : L.graph ≤ delete G {a} := by
    intro x y e
    obtain ⟨u, v, h, rfl, rfl, _⟩ := (L.edge_eq x y).1 e
    exact cut.core_literal h
  have exactVertex {x : ↥({a}ᶜ : Set (Fin n))} {B : Set SphereSpace} (hB : B ⊆ Δ) :
      x ∈ L.vertices ∧ L.chart (L.drawing.pt x) ∈ B ↔
        ∃ u, f u = x ∧ cut.coreDrawing.vertexPoint u ∈ B := by
    constructor
    · rintro ⟨hx, hu⟩
      obtain ⟨u, _, rfl⟩ := L.vertices_eq ▸ hx
      exact ⟨u, rfl, (L.vertex_position u) ▸ hu⟩
    · rintro ⟨u, rfl, hu⟩
      exact ⟨L.vertices_eq.symm ▸ ⟨u, hB hu, rfl⟩, (L.vertex_position u).symm ▸ hu⟩
  have exactRim x := (show x ∈ rim ↔ x ∈ L.vertices ∧ L.chart (L.drawing.pt x) ∈ frontier Δ from
    ⟨fun hx => ⟨hRpos _ hx, (locateR (hRpos _ hx)).1 hx⟩, fun hx => (locateR hx.1).2 hx.2⟩).trans
      (exactVertex hΔ.isClosed.frontier_subset)
  refine ⟨f, L, R, fun _ => rfl, hR, drawR, hpart, hIR, host, ?_,
    fun x => locateI.trans (exactVertex interior_subset), exactRim⟩
  intro x hx y e
  obtain ⟨hxV, hxI⟩ := locateI.1 hx
  rw [L.vertices_eq] at hxV
  obtain ⟨u, _, rfl⟩ := hxV
  rw [L.vertex_position] at hxI
  obtain ⟨B, hB⟩ := cut.coreDrawing.walkTrace_boundary_of_cycle P hP
  let u' : cut.vertices := ⟨u.val, cut.core_subset u.2⟩
  have hu' : (cut.drawing.vertex u').val ∈ interior Δ := cut.same_vertex u ▸ hxI
  obtain ⟨v, hv, _, all⟩ := cut.disc_portion_after_clearing C ({a} : Set (Fin n))
    (fun c hc => cleared c hc.1 (fun he => hc.2 (mem_singleton_iff.2 he)))
    hΔ (front.trans hB) clean u' hu'
  have same : v = u := Subtype.ext hv
  subst v
  obtain ⟨w, euw, heq, _, hline⟩ := all y.val y.2 e
  have hw : f w = y := Subtype.ext heq
  have hpt := (cut.coreDrawing.incident w ⟨s(u, w), euw⟩).2 (Sym2.mem_mk_right _ _)
  refine ⟨?_, (L.edge_eq _ _).2 ⟨u, w, euw, rfl, hw, hline⟩⟩
  rw [L.vertices_eq]
  exact ⟨w, hline hpt, hw⟩

end Paper2.HighTangle
