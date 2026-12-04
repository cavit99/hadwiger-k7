module

public import Paper2.ExtKNTW18Nest.AnnularSplice
public import Paper2.ExtKNTW18Nest.AnnularSphere
import Paper2.ExtKNTW18Nest.EarOrder
import Paper2.ExtKNTW18Nest.RotateArcs
import Paper2.ExtKNTW18Nest.WeightedEar
import Paper2.ExtKNTW18Nest.AnnularBridge
import Paper2.ExtKNTW18Nest.AnnularBankOrder
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- Identify ring vertices by their positions on the drawn frontier. -/
theorem circuit_frontier_vertices (P : Presentation N) {C : Graph V E} {D : Set EuclideanPlane}
    (hC : C ≤ N.G) (hD : IsClosedDisc D) (hbd : discBd D = graphDrawingSubgraphU P.Γ C) :
    {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D} = V(C) := by
  rw [frontier_eq_discBd_plane hD, hbd]
  refine subset_antisymm (fun v hv => ?_) (fun v hv => ?_)
  · exact mem_vertexSet_of_vertexPt_mem P.Γ hC hv.1 (hv.2 ((mem_vertexSet_iff P.Γ hv.1).mpr rfl))
  · exact ⟨hC.vertexSet_mono hv, graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv⟩

/-- Transfer a clockwise chart to the corresponding bank on the
sphere and recover the same vertex coordinates at every basepoint. -/
theorem annular_bank_chart {G : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd D) φ)
    (hbd : discBd (OnePoint.some '' D) = OnePoint.some '' discBd D) :
    ∃ Φ : Circle ≃ₜ discBd (OnePoint.some '' D), ∃ z : V → Circle,
      InjOn z Ω.bar ∧ (∀ v ∈ Ω.bar, (Φ (z v)).1 = OnePoint.some (vertexPt Γ v)) ∧
      SetAgreesWithOArcHomeo (fun v => {OnePoint.some (vertexPt Γ v)}) Ω _ Φ := by
  classical
  let j : subBd D ≃ₜ discBd (OnePoint.some '' D) :=
    ((Homeomorph.setCongr (subBd_eq_discBd_plane hD)).trans
      ((OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)).isEmbedding.homeomorphImage _)).trans
      (Homeomorph.setCongr hbd.symm)
  let Φ := φ.trans j
  have hΦ (x : Circle) : (Φ x).1 = OnePoint.some (φ x).1 := rfl
  have hpt (v : V) (hv : v ∈ Ω.bar) : vertexPt Γ v ∈ subBd D :=
    hag.1 v hv ((mem_vertexSet_iff Γ (hΩ ▸ hv).1).mpr rfl)
  let z (v : V) := if hv : v ∈ Ω.bar then φ.symm ⟨vertexPt Γ v, hpt v hv⟩ else 1
  have hz (v : V) (hv : v ∈ Ω.bar) : (φ (z v)).1 = vertexPt Γ v := by
    simp [z, hv]
  refine ⟨Φ, z, ?_, fun v hv => (hΦ _).trans (congrArg OnePoint.some (hz v hv)), ?_⟩
  · intro u hu v hv heq
    exact vertexPt_injOn Γ (hΩ ▸ hu).1 (hΩ ▸ hv).1
      ((hz u hu).symm.trans (heq ▸ hz v hv))
  · refine ⟨fun v hv => singleton_subset_iff.mpr (hbd.symm ▸ mem_image_of_mem _
      (subBd_eq_discBd_plane hD ▸ hpt v hv)), ?_⟩
    intro u v w h
    obtain ⟨a, b, c, hab, hbc, hca, hu, hv, hw⟩ := hag.2 _ _ _ h
    have hV (x : V) (hx : x ∈ Ω.bar) (t : ℝ)
        (ht : (φ (Circle.exp t)).1 ∈ graphDrawingVertexSet Γ x) :
        (Φ (Circle.exp t)).1 ∈ ({OnePoint.some (vertexPt Γ x)} : Set (OnePoint EuclideanPlane)) :=
      mem_singleton_iff.mpr ((hΦ _).trans (congrArg OnePoint.some
        ((mem_vertexSet_iff Γ (hΩ ▸ hx).1).mp ht)))
    exact ⟨a, b, c, hab, hbc, hca, hV u (h.2.1 u (by simp)) a hu,
      hV v (h.2.1 v (by simp)) b hv, hV w (h.2.1 w (by simp)) c hw⟩

/-- The marked points on a transported shell bank are exactly the
points of the original cyclic order. -/
theorem annular_bank_marked_vertices {G B : Graph V E} (Γ : GraphDrawing G EuclideanPlane)
    (hB : B ≤ G) (M : GraphDrawing B (OnePoint EuclideanPlane))
    (hM : ∀ v : V(B), (M.iso.vertexEquiv v).1 = OnePoint.some (vertexPt Γ v.1))
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) {Ω : CyclicPerm V}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D}) (hBΩ : Ω.bar ⊆ V(B))
    (hbd : discBd (OnePoint.some '' D) = OnePoint.some '' discBd D) :
    discBd (OnePoint.some '' D) ∩ M.drawing.V =
      (fun v => OnePoint.some (vertexPt Γ v)) '' Ω.bar := by
  refine subset_antisymm ?_ ?_
  · rintro u ⟨hu, huM⟩
    obtain ⟨v, heq⟩ := M.iso.vertexEquiv.surjective ⟨u, huM⟩
    have hpoint : OnePoint.some (vertexPt Γ v.1) = u :=
      (hM v).symm.trans (congrArg Subtype.val heq)
    refine ⟨v.1, hΩ.symm ▸ ⟨hB.vertexSet_mono v.2, ?_⟩, hpoint⟩
    obtain ⟨x, hx, hx'⟩ := hbd ▸ hu
    intro y hy
    have he := (OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)).injective (hx'.trans hpoint.symm)
    exact frontier_eq_discBd_plane hD ▸ ((mem_vertexSet_iff Γ (hB.vertexSet_mono v.2)).mp hy).symm ▸ he ▸ hx
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨hbd.symm ▸ mem_image_of_mem _ ?_, ?_⟩
    · exact frontier_eq_discBd_plane hD ▸ (hΩ ▸ hv).2 ((mem_vertexSet_iff Γ (hΩ ▸ hv).1).mpr rfl)
    · change OnePoint.some (vertexPt Γ v) ∈ M.drawing.V
      exact hM ⟨v, hBΩ hv⟩ ▸ (M.iso.vertexEquiv ⟨v, hBΩ hv⟩).2

/-- Read a weighted cut's marked points starting immediately after a
specified slit angle, starting at the slit when it is a marked point. -/
theorem WeightedCut.clockwise_bank_at_angle {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane} (W : WeightedCut S U P C R d)
    {Y : Type} [TopologicalSpace Y] {K : Set Y} {φ : Circle ≃ₜ K} {ν : V → Y}
    (hag : SetAgreesWithOArcHomeo (fun v => {ν v}) W.Ω K φ)
    (a : Circle) (z : V → Circle) (hz : InjOn z W.Ω.bar)
    (hcoord : ∀ v ∈ W.Ω.bar, (φ (z v)).1 = ν v) :
    ∃ t : Fin (W.n + 1) → V, Function.Injective t ∧ range t = W.Ω.bar ∧
      W.Ω.IsClockwiseSeq (List.ofFn t) ∧ StrictMono (fun i => a.angleDiff (z (t i))) ∧
      (∀ v ∈ W.Ω.bar, z v = a → t 0 = v) := by
  obtain ⟨p, t, ht, htr, htc, hts, ht0⟩ := clockwise_enumeration_from_angle
    (fun hx hy => (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)
    hag (W.range_t ▸ (range_nonempty W.t)) a z hz
    (fun v hv => mem_singleton_iff.mpr (hcoord v hv))
  have hnp : p = W.n := by
    have h₁ := ncard_range_of_injective ht
    have h₂ := ncard_range_of_injective W.injective
    rw [htr, ← W.range_t, h₂] at h₁
    simp only [Nat.card_fin] at h₁
    omega
  subst p
  exact ⟨t, ht, htr, htc, hts, ht0⟩

/-- Once the stripped shell has been scheduled against the old bank,
reinstating the original ring edges and weighted boundary produces
the enlarged cut. The scheduled band may come from either type of
slit through the old frontier. -/
theorem weighted_cut_of_scheduled_annulus (hcomp : S.IsComposition U N)
    (P : Presentation N) {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : N.IsNest P C) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (W : WeightedCut S U P C R d) {i : Fin s} (hDR : W.disc ⊆ R i) (hRo : R i ⊆ P.Δ)
    (hno : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc)
    {B : Graph V E}
    (hB : B ≤ coreInDisc S U P (R i)) (hBV : V(C i) ⊆ V(B))
    (hU : subgraphUnion (coreInDisc S U P (R i))
      (subgraphUnion (coreInDisc S U P (R i)) (coreInDisc S U P W.disc) (C i)) B =
      coreInDisc S U P (R i))
    (hCB : C i ≤ coreInDisc S U P (R i))
    (hinterface : V(coreInDisc S U P W.disc) ∩ V(B) = W.Ω.bar)
    {φ : Circle ≃ₜ subBd (R i)} {Ω : CyclicPerm V} (hφ : IsClockwiseDiscHomeo (R i) φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (R i)})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd (R i)) φ)
    {q : ℕ} (hq : 1 < q) (r : Fin (q + 1) → V) (hr : Function.Injective r)
    (hrange : range r = Ω.bar)
    (hclock : Ω.IsClockwiseSeq (List.ofFn r) ∨ Ω.IsClockwiseSeq (List.ofFn fun j => r (-j)))
    (t : Fin (W.n + 1) → V) (ht : range t = W.Ω.bar)
    (horder : (∃ k : Fin (W.n + 1), ∀ j, t j = W.t (j + k)) ∨
      (∃ k : Fin (W.n + 1), ∀ j, t j = W.t (k - j)))
    (hsplice : ∀ (_K : AnnularRingClosure (coreInDisc S U P (R i)) (coreInDisc S U P W.disc) B r)
      (a : BoundaryArcs V W.n), a.CoversEdges (coreInDisc S U P W.disc) →
      (∀ j, j ∈ a.slots (t j)) →
      V(coreInDisc S U P W.disc) ∩ V(B) ⊆ range t →
      ∃ c : BoundaryArcs V q, c.CoversEdges (coreInDisc S U P (R i)) ∧
        (∀ j, j ∈ c.slots (r j)) ∧
        ∀ j, ∃ k, (c.traversers V(coreInDisc S U P (R i)) j).ncard ≤
          (a.traversers V(coreInDisc S U P W.disc) k).ncard + 2) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = R i := by
  have hA := coreInDisc_mono hcomp P W.closedDisc.isCompact.isClosed (hR i).isCompact.isClosed hDR
  have hrC := hrange.trans (hΩ.trans (circuit_frontier_vertices P (hC.1 i).1 (hR i) (hbd i)))
  let r' (j : Fin (q + 1)) := r (-j)
  have hr' : Function.Injective r' := fun _ _ h => neg_injective (hr h)
  have hrr' : range r' = range r := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact mem_range_self (-j)
    · rintro ⟨j, rfl⟩
      exact ⟨-j, by simp [r']⟩
  have hnext : ∀ e ∈ E(C i), ∃ j : Fin (q + 1), (C i).IsLink e (r j) (r (j + 1)) := by
    rcases hclock with hc | hc
    · exact ring_link_to_successor P.Γ (hC.1 i) (hR i) (hbd i) hag hq r hr hrC hrange hc
    · intro e he
      obtain ⟨j, hj⟩ := ring_link_to_successor P.Γ (hC.1 i) (hR i) (hbd i) hag hq r' hr'
        (hrr'.trans hrC) (hrr'.trans hrange) hc e he
      refine ⟨-(j + 1), ?_⟩
      simpa only [r', show -(j + 1) + 1 = -j by abel] using hj.symm
  let K := close_annular_ring hA hB hCB hBV hU r hnext
  obtain ⟨a, ha, hroot, hgap⟩ := W.arcs_for_annular_bank t horder
  obtain ⟨c, hc, hcr, hcg⟩ := hsplice K a ha hroot (hinterface.trans ht.symm).subset
  have hload (j : Fin (q + 1)) :
      ∃ k, (c.traversers V(coreInDisc S U P (R i)) j).ncard ≤
        (W.arcs.traversers V(coreInDisc S U P W.disc) k).ncard + 2 := by
    obtain ⟨k, hk⟩ := hcg j
    obtain ⟨l, hl⟩ := hgap k
    exact ⟨l, hl ▸ hk⟩
  rcases hclock with hclock | hclock
  · exact weighted_cut_at_circuit_of_annular_budget P hC.1 hR hbd hnest hC.2.1 W hDR hRo hno
      hφ hΩ hag (Nat.zero_lt_of_lt hq) r hr hrange hclock
      (consecutive_ring_links P.Γ (hC.1 i) (hR i) (hbd i) hΩ hag
        (Nat.zero_lt_of_lt hq) r hr hrange hclock) c hc hcr hload
  · obtain ⟨c', hcs, hcg'⟩ := reverse_arc_assignment c
    have hc' : c'.CoversEdges (coreInDisc S U P (R i)) := by
      intro e he
      obtain ⟨j, hj⟩ := hc e he
      exact ⟨-j, fun v hv => (hcs _ _).2 (by simpa only [neg_neg] using hj v hv)⟩
    have hr'Range := hrr'.trans hrange
    refine weighted_cut_at_circuit_of_annular_budget P hC.1 hR hbd hnest hC.2.1 W hDR hRo hno
      hφ hΩ hag (Nat.zero_lt_of_lt hq) r' hr' hr'Range hclock
      (consecutive_ring_links P.Γ (hC.1 i) (hR i) (hbd i) hΩ hag
        (Nat.zero_lt_of_lt hq) r' hr' hr'Range hclock) c' hc'
      (fun j => (hcs _ _).2 (hcr (-j))) (fun j => ?_)
    rw [hcg']
    exact hload _

/-- Bridge scheduling only uses the graph projected from the opening;
the source may include a slit edge that projects to a single vertex. -/
theorem schedule_annulus_from_projection {X F : Type} {T : Society X F}
    (hT : T.IsRuralSociety) {B : Graph V E} {A C : Set V}
    (π : X → V) (hV : MapsTo π V(T.G) V(B))
    (hE : ∀ e x y, T.G.IsLink e x y → π x = π y ∨ ∃ e', B.IsLink e' (π x) (π y))
    (hfront : ∀ x ∈ V(T.G), π x ∈ A ∪ C → x ∈ T.Ω.bar)
    (hconv : ∀ {Q : Graph V E} {u v : V}, IsGraphPathWithEnds B Q u v → u ≠ v →
      u ∈ C → v ∈ C → V(Q) ⊆ (V(B) \ (A ∪ C)) ∪ {u, v} → False)
    {p q : ℕ} (ss : Fin (p + 1) → X) (rr : Fin (q + 1) → X)
    (hs : Function.Injective ss) (hr : Function.Injective rr)
    (hbar : T.Ω.bar = range ss ∪ range rr) (hsep : Disjoint (range ss) (range rr))
    (hrr : MapsTo π (range rr) C) (hπ : InjOn π (range rr))
    (hcross₁ : ∀ {i j x y}, i < j → y < x → T.Ω.Crosses (rr i) (ss x) (rr j) (ss y))
    (hcross₂ : ∀ {i x y z}, x < y → y < z → T.Ω.Crosses (ss x) (ss z) (rr i) (ss y)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs X q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges T.G ∧
      (∀ i, i ∈ a.slots (rr i)) ∧
      (∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ a.slots (ss j)) ∧
      (∀ i, (a.traversers V(T.G) i).ncard ≤ 2) ∧
      a.traversers V(T.G) (Fin.last q) = ∅ ∧
      ∀ j k, j.val + 1 = k.val → (a.slots (rr j) ∩ a.slots (rr k)).Nonempty := by
  refine schedule_opened_annular_shell hT ss rr hs hr hbar hsep
    (fun {i j x y} hij hyx _ => hcross₁ (i := i) (j := j) (x := x) (y := y) hij hyx)
    (fun {i x y z} hxy hyz _ => hcross₂ (i := i) (x := x) (y := y) (z := z) hxy hyz) ?_
  exact opened_shell_bridge_has_one_ring_foot π (fun _ h => hV h) hE hfront
    (hbar.symm ▸ subset_union_right) hrr hπ hconv

/-- An angular reversal fixing the first foot is the cyclic negation
of the index. -/
theorem annular_rotation_or_reversal {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane} (W : WeightedCut S U P C R d)
    (t : Fin (W.n + 1) → V) (ht : range t = W.Ω.bar)
    (hclock : W.Ω.IsClockwiseSeq (List.ofFn t) ∨
      W.Ω.IsClockwiseSeq (List.ofFn (fun j => t (-j)))) :
    (∃ k : Fin (W.n + 1), ∀ j, t j = W.t (j + k)) ∨
    (∃ k : Fin (W.n + 1), ∀ j, t j = W.t (k - j)) := by
  rcases hclock with hc | hc
  · exact Or.inl (W.clockwise_enum_rotation t ht hc)
  · have ht' : range (fun j : Fin (W.n + 1) => t (-j)) = W.Ω.bar := by
      refine subset_antisymm (fun _ ⟨j, hj⟩ => hj ▸ ht ▸ mem_range_self (-j)) ?_
      intro v hv
      obtain ⟨j, rfl⟩ := ht.symm ▸ hv
      exact ⟨-j, by simp⟩
    obtain ⟨k, hk⟩ := W.clockwise_enum_rotation (fun j => t (-j)) ht' hc
    exact Or.inr ⟨k, fun j => by simpa only [neg_neg, sub_eq_add_neg, add_comm k] using hk (-j)⟩

/-- In an opening, the labelled projection tracks the point of each
original vertex and retains one incidence pair for each original edge. -/
theorem annular_open_graph_projection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Graph V E} (M : GraphDrawing B X) (H : Drawing Y) (f : Y → X) (u₀ : V)
    (z : V → X) (hM : ∀ v : V(B), (M.iso.vertexEquiv v).1 = z v.1)
    (hV : H.V = f ⁻¹' M.drawing.V) (honto : ∀ w ∈ M.drawing.V, ∃ y ∈ H.V, f y = w)
    (eb : E(M.drawing.toGraph) ≃ E(H.toGraph))
    (hproj : ∀ e : E(M.drawing.toGraph), ∀ x y, H.toGraph.IsLink (eb e).1 x y →
      M.drawing.toGraph.IsLink e.1 (f x) (f y)) :
    ∃ π : Y → V, π '' H.V = V(B) ∧ (∀ y ∈ H.V, z (π y) = f y) ∧
      (∀ e x y, H.toGraph.IsLink e x y → ∃ e', B.IsLink e' (π x) (π y)) ∧
      ∀ e ∈ E(B), ∃ g x y, H.toGraph.IsLink g x y ∧ B.IsLink e (π x) (π y) := by
  obtain ⟨π, lift, hcoord, hπ, hlink⟩ := annular_projection_labels M H f u₀ hV honto eb hproj
  refine ⟨π, hπ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv⟩ := hcoord y hy
    exact (hM ⟨π y, v⟩).symm.trans hv
  · intro e x y he
    exact ⟨(lift.symm ⟨e, he.edge_mem⟩).1, hlink _ x y (by simpa using he)⟩
  · intro e he
    obtain ⟨x, y, he'⟩ := H.toGraph.exists_isLink_of_mem_edgeSet (lift ⟨e, he⟩).2
    exact ⟨_, x, y, he', hlink ⟨e, he⟩ x y he'⟩

end Paper2.ExtKNTW18Nest
