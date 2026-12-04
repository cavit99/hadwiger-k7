module

public import Paper2.Surfaces.TWCropPreparation
public import Paper2.ExtTW2022.CleanCells
import Paper2.ExtTW2022.BoundaryAlternation
import Paper2.ExtTW2022.CollarObstruction
import Paper2.ExtTW2022.NooseSeparator
import GraphMinor.GM07.MatchDiscs
import GraphMinor.GM09.Section9
import GraphMinor.Surface.Crossing
import GraphMinor.Surface.SurfaceGraph
import GraphMinor.Surface.TriPath

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Set SimpleGraph Surface Paper2.Surfaces

/-- A small cell cannot contain two edges with four distinct node ends. -/
theorem disjoint_node_edges_of_small_cells {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} (D : TWDecomposition S G) {e f : G.edgeSet}
    (hEnds : Disjoint {v | v ∈ e.val} {v | v ∈ f.val})
    (hNodes : ∀ v, v ∈ e.val ∨ v ∈ f.val → v ∈ D.nodes)
    {Δ Γ : Set S} (hΔ : Δ ∈ D.cells) (hΓ : Γ ∈ D.cells) (hSmall : ¬ D.IsVortex Δ)
    (he : e ∈ D.cellEdges Δ) (hf : f ∈ D.cellEdges Γ) :
    Disjoint (D.drawing.line e) (D.drawing.line f) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  by_cases heq : Δ = Γ
  · subst Γ
    have hCard (g : G.edgeSet) : ({v | v ∈ g.val} : Set V).ncard = 2 := by
      obtain ⟨⟨x, y⟩, hxy⟩ := g
      have hne := (G.mem_edgeSet.mp hxy).ne
      have heq : {v | v ∈ s(x, y)} = ({x, y} : Set V) := Set.ext fun _ => Sym2.mem_iff
      rw [heq, ncard_pair hne]
    have hSub : {v | v ∈ e.val} ∪ {v | v ∈ f.val} ⊆ D.boundary Δ := by
      intro v hv
      change D.drawing.point v ∈ discBd Δ
      by_contra h
      apply hNodes v hv Δ hΔ
      refine ⟨?_, h⟩
      rcases hv with h | h
      · exact he ((D.drawing.line_vertices e v).mpr h)
      · exact hf ((D.drawing.line_vertices f v).mpr h)
    have hLe := ncard_le_ncard hSub
    rw [ncard_union_eq hEnds, hCard, hCard] at hLe
    exact hSmall hLe
  · obtain ⟨v, rfl⟩ := D.meet_vertices hΔ hΓ heq ⟨he hp, hf hq⟩
    exact Set.disjoint_left.mp hEnds ((D.drawing.line_vertices e v).mp hp)
      ((D.drawing.line_vertices f v).mp hq)

/-- Two edges of a grounded cycle with disjoint ends have disjoint
drawing arcs when all the vertices of the cycle are on the rendition rim. -/
theorem rim_cycle_edge_arcs_disjoint {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices ⊆ Ω.bar) {e f : G.edgeSet}
    (he : e.val ∈ C.cycle.edges) (hf : f.val ∈ C.cycle.edges)
    (hEnds : Disjoint {v | v ∈ e.val} {v | v ∈ f.val}) :
    Disjoint (R.rendition.dec.drawing.line e) (R.rendition.dec.drawing.line f) := by
  obtain ⟨i, hi⟩ := (C.mem_edges_iff e.val).mp he
  obtain ⟨j, hj⟩ := (C.mem_edges_iff f.val).mp hf
  refine disjoint_node_edges_of_small_cells R.rendition.dec hEnds ?_
    (C.cell_mem i) (C.cell_mem j) (C.cell_small i)
    (C.path_in_cell i e hi) (C.path_in_cell j f hj)
  intro v hv
  exact R.rendition.rim_nodes (hRim (hv.elim (Walk.mem_support_of_mem_edges he)
    (Walk.mem_support_of_mem_edges hf)))

/-- The union of a walk's edge arcs, or its vertex point for the nil walk. -/
@[expose] def walkDrawing {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : TWCrossingDrawing S G) : {a b : V} → G.Walk a b → Set S
  | a, _, .nil => {D.point a}
  | _, _, .cons h p => D.line ⟨_, G.mem_edgeSet.mpr h⟩ ∪ walkDrawing D p

/-- A walk draws a compact connected set containing both endpoints. -/
theorem walkDrawing_properties {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : TWCrossingDrawing S G) {a b : V} (p : G.Walk a b) :
    D.point a ∈ walkDrawing D p ∧ D.point b ∈ walkDrawing D p ∧
    IsCompact (walkDrawing D p) ∧ IsConnected (walkDrawing D p) ∧
    walkDrawing D p ⊆ D.support := by
  induction p with
  | nil => exact ⟨rfl, rfl, isCompact_singleton, isConnected_singleton,
      singleton_subset_iff.mpr (Or.inl (mem_range_self _))⟩
  | @cons x y z hadj p ih =>
    let e : G.edgeSet := ⟨s(x,y), G.mem_edgeSet.mpr hadj⟩
    have hLine := D.ends e (x := x) (y := y) rfl
    refine ⟨Or.inl hLine.left_mem, Or.inr ih.2.1, hLine.isCompact.union ih.2.2.1, ?_,
      union_subset (fun w hw => Or.inr (mem_iUnion.mpr ⟨e, hw⟩)) ih.2.2.2.2⟩
    have hPre : IsPreconnected (D.line e) := by
      obtain ⟨φ, _, _⟩ := hLine
      have heq : D.line e = range (Subtype.val ∘ φ) := by
        ext w
        exact ⟨fun hw => ⟨φ.symm ⟨w, hw⟩, by simp⟩, fun ⟨t, ht⟩ => ht ▸ (φ t).property⟩
      rw [heq]
      exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)
    exact ⟨⟨_, Or.inl hLine.left_mem⟩, IsPreconnected.union'
      ⟨_, hLine.right_mem, ih.1⟩ hPre ih.2.2.2.1.isPreconnected⟩

/-- A point of the walk drawing belongs to a vertex or edge of the walk. -/
theorem mem_walkDrawing {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : TWCrossingDrawing S G) {a b : V} (p : G.Walk a b) {z : S}
    (hz : z ∈ walkDrawing D p) :
    (∃ v ∈ p.support, D.point v = z) ∨ ∃ e : G.edgeSet, e.val ∈ p.edges ∧ z ∈ D.line e := by
  induction p with
  | nil => exact Or.inl ⟨_, Walk.start_mem_support _, hz.symm⟩
  | @cons a b c h p ih =>
    rcases hz with hz | hz
    · exact Or.inr ⟨⟨s(a,b), G.mem_edgeSet.mpr h⟩, by simp, hz⟩
    · rcases ih hz with ⟨v, hv, he⟩ | ⟨e, he, hz⟩
      · exact Or.inl ⟨v, List.mem_cons_of_mem _ hv, he⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hz⟩

/-- A walk using exterior edges cannot cross a pair of radial
arms from the rim to the vortex if its vertices avoid both arms. -/
theorem exterior_walk_cannot_cross_radial_walks {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {u v a c b d : V} (p : G.Walk u a) (q : G.Walk v c) (w : G.Walk b d)
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) (huv : u ≠ v)
    (hExterior : ∀ e ∈ R.rendition.dec.cellEdges R.vortex,
      e.val ∉ p.edges ∧ e.val ∉ q.edges ∧ e.val ∉ w.edges)
    (hpw : Disjoint (twWalkVertices p) (twWalkVertices w))
    (hqw : Disjoint (twWalkVertices q) (twWalkVertices w)) :
    ¬ PairsCrossOn (discBd R.vortex) (R.point a) (R.point c) (R.point b) (R.point d) := by
  let D := R.rendition.dec.drawing
  let E := R.rendition.disk
  intro hCross
  have hSub {x y : V} (s : G.Walk x y) (hx : R.point x ∉ discInt R.vortex)
      (he : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ s.edges) :
      walkDrawing D s ⊆ E \ discInt R.vortex := by
    intro z hz
    refine ⟨R.rendition.drawing_le ((walkDrawing_properties D s).2.2.2.2 hz), ?_⟩
    have hEdge {e : G.edgeSet} (hs : e.val ∈ s.edges) (hl : z ∈ D.line e) : z ∉ discInt R.vortex :=
      Set.disjoint_left.mp (edge_avoids_vortex_interior hS R (fun h => he e h hs)) hl
    rcases mem_walkDrawing D s hz with ⟨k, hk, rfl⟩ | ⟨e, he', hz⟩
    · by_cases hn : s.Nil
      · cases hn
        exact (show k = x from by simpa using hk).symm ▸ hx
      · obtain ⟨e, he', hk'⟩ := (s.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hk
        exact hEdge (e := ⟨e, s.edges_subset_edgeSet he'⟩) he' ((D.line_vertices _ _).mpr hk')
    · exact hEdge he' hz
  have hVSub : R.vortex ⊆ E := R.rendition.cells_le _ R.vortex_mem
  have hOuter {x : V} (hx : x ∈ Ω.bar) : D.point x ∈ discBd E :=
    show x ∈ R.rendition.dec.boundary E from R.rendition.rim ▸ hx
  have hRim {x : V} (hx : x ∈ Ω.bar) : R.point x ∉ discInt R.vortex := fun h =>
    (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) (R.rendition.dec.closedDisc _ R.vortex_mem) hVSub h).2
      (hOuter hx)
  have hP := hSub p (hRim hu) (fun e he => (hExterior e he).1)
  have hQ := hSub q (hRim hv) (fun e he => (hExterior e he).2.1)
  have hW := hSub w (fun h => h.2 hCross.2.1) (fun e he => (hExterior e he).2.2)
  have hDis {x y x' y' : V} (s : G.Walk x y) (s' : G.Walk x' y')
      (hs : walkDrawing D s ⊆ E \ discInt R.vortex)
      (hDis : Disjoint (twWalkVertices s) (twWalkVertices s')) :
      Disjoint (walkDrawing D s) (walkDrawing D s') := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have hSupport {x y k : V} (m : G.Walk x y) (hk : D.point k ∈ walkDrawing D m) :
        k ∈ m.support := by
      rcases mem_walkDrawing D m hk with ⟨v, hv, he⟩ | ⟨e, he, hLine⟩
      · exact D.point.injective he ▸ hv
      · exact Walk.mem_support_of_mem_edges he ((D.line_vertices e k).mp hLine)
    by_cases hV : z ∈ range D.point
    · obtain ⟨k, rfl⟩ := hV
      exact Set.disjoint_left.mp hDis (hSupport s hz) (hSupport s' hz')
    · rcases mem_walkDrawing D s hz with ⟨k, _, rfl⟩ | ⟨e, he, hze⟩
      · exact hV (mem_range_self k)
      rcases mem_walkDrawing D s' hz' with ⟨k, _, rfl⟩ | ⟨f, hf, hzf⟩
      · exact hV (mem_range_self k)
      have hne : e ≠ f := by
        rintro rfl
        exact Set.disjoint_left.mp hDis (Walk.mem_support_of_mem_edges he (Sym2.out_fst_mem _))
          (Walk.mem_support_of_mem_edges hf (Sym2.out_fst_mem _))
      have hInside := (crossing_edges_mem_vortex hClean hne hze hzf hV).1 hze
      have hOff : z ∉ discBd R.vortex := fun hb => hV
        (R.rendition.dec.boundary_vertices _ R.vortex_mem ⟨hb, (walkDrawing_properties D s).2.2.2.2 hz⟩)
      exact (hs hz).2 ⟨hInside, hOff⟩
  obtain ⟨huP, haP, hPc, hPC, _⟩ := walkDrawing_properties D p
  obtain ⟨hvQ, hcQ, hQc, hQC, _⟩ := walkDrawing_properties D q
  obtain ⟨hbW, hdW, hWc, hWC, _⟩ := walkDrawing_properties D w
  obtain ⟨z, hz, hw⟩ := exterior_connector_meets_radial_arms R.rendition.isDisc
    (R.rendition.dec.closedDisc _ R.vortex_mem) hVSub hPc hQc hWc hPC hQC hWC
    (union_subset (union_subset hP hQ) hW) ⟨huP, hOuter hu⟩
    ⟨hvQ, hOuter hv⟩ (R.point.injective.ne huv) haP hcQ hbW hdW hCross
  exact hz.elim (fun hz => Set.disjoint_left.mp (hDis p w hP hpw) hz hw)
    (fun hz => Set.disjoint_left.mp (hDis q w hQ hqw) hz hw)

private theorem exists_edge_arc_intersection_of_cross {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    {a c b d : V} (p : G.Walk a c) (q : G.Walk b d)
    (hDis : Disjoint (twWalkVertices p) (twWalkVertices q)) (hCross : Ω.Crosses a c b d) :
    ∃ e f : G.edgeSet, ∃ z, e.val ∈ p.edges ∧ f.val ∈ q.edges ∧ e ≠ f ∧
      z ∈ R.rendition.dec.drawing.line e ∧ z ∈ R.rendition.dec.drawing.line f ∧ z ∉ range R.point := by
  let D := R.rendition.dec.drawing
  obtain ⟨_, φ, hOrder⟩ := R.rendition.order
  have hSetOrder : SetAgreesWithOArcHomeo (fun v => {D.point v}) Ω (discBd R.rendition.disk) φ := by
    refine ⟨fun v hv => singleton_subset_iff.mpr (hOrder.1 v hv), ?_⟩
    exact hOrder.2
  have hPairs := pairsCrossOn_of_crosses_set (fun h h' => h.trans h'.symm)
    (fun h h' => D.point.injective (h.symm.trans h')) hSetOrder hCross rfl rfl rfl rfl
  obtain ⟨ha, hc, hpComp, hpCon, hpSub⟩ := walkDrawing_properties D p
  obtain ⟨hb, hd, hqComp, hqCon, hqSub⟩ := walkDrawing_properties D q
  obtain ⟨z, hzP, hzQ⟩ := disc_crossing R.rendition.disk (walkDrawing D p) (walkDrawing D q)
    (D.point a) (D.point c) (D.point b) (D.point d) R.rendition.isDisc
    (hpSub.trans R.rendition.drawing_le) (hqSub.trans R.rendition.drawing_le)
    hpComp hqComp hpCon hqCon ha hc hb hd hPairs
  rcases mem_walkDrawing D p hzP with ⟨u, hu, rfl⟩ | ⟨e, he, hzE⟩
  · rcases mem_walkDrawing D q hzQ with ⟨v, hv, he⟩ | ⟨f, hf, hzF⟩
    · exact (Set.disjoint_left.mp hDis hu ((D.point.injective he) ▸ hv)).elim
    · exact (Set.disjoint_left.mp hDis hu (Walk.mem_support_of_mem_edges hf
        ((D.line_vertices f u).mp hzF))).elim
  · rcases mem_walkDrawing D q hzQ with ⟨v, hv, rfl⟩ | ⟨f, hf, hzF⟩
    · exact (Set.disjoint_left.mp hDis (Walk.mem_support_of_mem_edges he
        ((D.line_vertices e v).mp hzE)) hv).elim
    · have hEnds : Disjoint {v | v ∈ e.val} {v | v ∈ f.val} :=
        Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hDis
          (Walk.mem_support_of_mem_edges he hu) (Walk.mem_support_of_mem_edges hf hv)
      refine ⟨e, f, z, he, hf, ?_, hzE, hzF, ?_⟩
      · rintro rfl
        exact Set.disjoint_left.mp hEnds (Sym2.out_fst_mem _) (Sym2.out_fst_mem _)
      · rintro ⟨x, rfl⟩
        exact Set.disjoint_left.mp hEnds ((D.line_vertices e x).mp hzE)
          ((D.line_vertices f x).mp hzF)

/-- Two disjoint arcs of the grounded rim cycle cannot join alternating
pairs on the boundary of the rendition disc. -/
theorem rim_cycle_walks_do_not_cross {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices ⊆ Ω.bar) {a c b d : V}
    (p : G.Walk a c) (q : G.Walk b d) (hp : ∀ e ∈ p.edges, e ∈ C.cycle.edges)
    (hq : ∀ e ∈ q.edges, e ∈ C.cycle.edges) (hDis : Disjoint (twWalkVertices p) (twWalkVertices q)) :
    ¬ Ω.Crosses a c b d := by
  intro hCross
  obtain ⟨e, f, z, he, hf, _, hzE, hzF, _⟩ := exists_edge_arc_intersection_of_cross (R := R) p q hDis hCross
  apply Set.disjoint_left.mp (rim_cycle_edge_arcs_disjoint C hRim (hp _ he) (hq _ hf) ?_) hzE hzF
  exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hDis
    (Walk.mem_support_of_mem_edges he hu) (Walk.mem_support_of_mem_edges hf hv)

/-- In a clean rendition, both paths of every cross use vortex edges. -/
theorem cross_walks_use_vortex {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (hClean : HasCleanCells R)
    {a c b d : V} (p : G.Walk a c) (q : G.Walk b d)
    (hDis : Disjoint (twWalkVertices p) (twWalkVertices q)) (hCross : Ω.Crosses a c b d) :
    (∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∈ p.edges) ∧
    (∃ f ∈ R.rendition.dec.cellEdges R.vortex, f.val ∈ q.edges) := by
  obtain ⟨e, f, z, he, hf, hne, hzE, hzF, hz⟩ := exists_edge_arc_intersection_of_cross (R := R) p q hDis hCross
  obtain ⟨heV, hfV⟩ := crossing_edges_mem_vortex hClean hne hzE hzF hz
  exact ⟨⟨e, heV, he⟩, ⟨f, hfV, hf⟩⟩

private theorem junction_mem_cycle {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    (j : Fin C.blocks) : C.junction j ∈ C.vertices := by
  have hNil : ¬ (C.path j).Nil := by
    intro h
    have hLen := C.path_nonempty j
    rw [h.length_eq_zero] at hLen
    omega
  obtain ⟨e, he, hEnd⟩ := ((C.path j).mem_support_iff_exists_mem_edges_of_not_nil hNil).mp
    (C.path j).start_mem_support
  exact Walk.mem_support_of_mem_edges ((C.mem_edges_iff e).mpr ⟨j, he⟩) hEnd

/-- A block cell has a junction on the trace of its grounded cycle. -/
private theorem junction_mem_block_cell {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    (j : Fin C.blocks) : R.point (C.junction j) ∈ C.cell j := by
  have hNil : ¬ (C.path j).Nil := fun h => (C.path_nonempty j).ne' h.length_eq_zero
  obtain ⟨e, he, hj⟩ := ((C.path j).mem_support_iff_exists_mem_edges_of_not_nil hNil).mp
    (C.path j).start_mem_support
  let f : G.edgeSet := ⟨e, (C.path j).edges_subset_edgeSet he⟩
  exact C.path_in_cell j f he ((R.rendition.dec.drawing.line_vertices f _).mpr hj)

/-- Every edge of a grounded nest cycle lies strictly inside all later
nooses and avoids all earlier closed noose discs. -/
theorem nest_cycle_edge_between_nooses {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hS : IsClosedSurface S) {n : ℕ} (N : R.Nest n) {i j : Fin n} (hij : i < j) :
    (∀ e : G.edgeSet, e.val ∈ (N.cycle i).cycle.edges →
      R.rendition.dec.drawing.line e ⊆ discInt (N.disk j)) ∧
    (∀ e : G.edgeSet, e.val ∈ (N.cycle j).cycle.edges →
      Disjoint (R.rendition.dec.drawing.line e) (N.disk i)) := by
  let D := R.rendition.dec
  have hMan (z : S) := (hS.2.2 z).isManifoldPoint
  have hSub := (N.nested hij).le
  have hDis {s t : Fin n} (hst : s ≠ t) {v : V} (hv : v ∈ (N.cycle s).vertices) :
      R.point v ∉ discBd (N.disk t) := by
    intro hb
    obtain ⟨k, hk⟩ := (grounded_trace_vertex_mem_iff (N.cycle t) v).mp (N.trace t ▸ hb)
    exact Set.disjoint_left.mp (N.disjoint hst) hv (hk ▸ junction_mem_cycle (N.cycle t) k)
  have hJ (s : Fin n) (k : Fin (N.cycle s).blocks) :
      R.point ((N.cycle s).junction k) ∈ discBd (N.disk s) := by
    rw [N.trace]
    exact (grounded_trace_vertex_mem_iff (N.cycle s) _).mpr ⟨k, rfl⟩
  have hOff {s t : Fin n} (hst : s ≠ t) {e : G.edgeSet}
      (he : e.val ∈ (N.cycle s).cycle.edges) :
      Disjoint (D.drawing.line e) (discBd (N.disk t)) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hb
    obtain ⟨v, _, rfl⟩ := (N.cycle t).trace_drawn_nodes
      ⟨N.trace t ▸ hb, Or.inr (mem_iUnion.mpr ⟨e, hz⟩)⟩
    exact hDis hst (Walk.mem_support_of_mem_edges he ((D.drawing.line_vertices e v).mp hz)) hb
  have hCell {s t : Fin n} (k : Fin (N.cycle s).blocks) :
      (N.cycle s).cell k ⊆ N.disk t ∨ (N.cycle s).cell k ⊆ (discInt (N.disk t))ᶜ := by
    rcases D.cell_in_crop_or_int_disjoint hS (N.disk_closed t) ((N.cycle s).cell_mem k)
        (N.trace t ▸ (N.cycle t).trace_off_cell_interior ((N.cycle s).cell_mem k)) with h | h
    · exact Or.inl h
    · exact Or.inr (((D.closedDisc _ ((N.cycle s).cell_mem k)).subset_closure_discInt).trans
        (closure_minimal (fun _ hz hi => Set.disjoint_left.mp h hz hi.1)
          ((N.disk_closed t).isOpen_discInt hMan).isClosed_compl))
  constructor
  · intro e he
    obtain ⟨k, hk⟩ := ((N.cycle i).mem_edges_iff e.val).mp he
    have hIn := (hCell (t := j) k).resolve_right fun h =>
      h (junction_mem_block_cell (N.cycle i) k)
        ⟨hSub (discBd_subset _ (hJ i k)), hDis hij.ne (junction_mem_cycle (N.cycle i) k)⟩
    exact fun _ hz => ⟨hIn ((N.cycle i).path_in_cell k e hk hz),
      fun hb => Set.disjoint_left.mp (hOff hij.ne he) hz hb⟩
  · intro e he
    obtain ⟨k, hk⟩ := ((N.cycle j).mem_edges_iff e.val).mp he
    have hOut := (hCell (t := i) k).resolve_left fun h =>
      (discInt_mono hMan (N.disk_closed i) hSub
        ⟨h (junction_mem_block_cell (N.cycle j) k),
          hDis hij.ne' (junction_mem_cycle (N.cycle j) k)⟩).2 (hJ j k)
    exact Set.disjoint_left.mpr fun _ hz hD => hOut ((N.cycle j).path_in_cell k e hk hz)
      ⟨hD, fun hb => Set.disjoint_left.mp (hOff hij.ne' he) hz hb⟩

/-- With two cycles the vortex misses the outside boundary. A contact
there would be a junction of both cycles. -/
theorem vortex_strictly_inside_of_two_cycles {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hS : IsClosedSurface S) {n : ℕ} (N : R.Nest n) (hn : 2 ≤ n) :
    R.vortex ⊆ discInt R.rendition.disk := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  intro p hp
  refine ⟨N.disk_le i (N.surrounds i hp),fun hBd => ?_⟩
  have hHit (k : Fin n) : ∃ v ∈ (N.cycle k).vertices, R.point v = p := by
    have hIn : p ∈ N.disk k := N.surrounds k hp
    have hOn : p ∈ discBd (N.disk k) := by
      by_contra h
      exact (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) (N.disk_closed k) (N.disk_le k)
        ⟨hIn,h⟩).2 hBd
    obtain ⟨l,hl⟩ := mem_iUnion.mp (N.trace k ▸ hOn)
    rcases (N.cycle k).arc_off_cells l R.vortex R.vortex_mem ⟨hl,hp⟩ with rfl | rfl
    · exact ⟨_,junction_mem_cycle (N.cycle k) l,rfl⟩
    · exact ⟨_,junction_mem_cycle (N.cycle k) ((N.cycle k).next l),rfl⟩
  obtain ⟨v,hv,hvp⟩ := hHit i
  obtain ⟨w,hw,hwp⟩ := hHit j
  have hvw := R.point.injective (hvp.trans hwp.symm)
  have hne : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact Set.disjoint_left.mp (N.disjoint hne) hv (hvw.symm ▸ hw)

/-- A walk from the rendition rim to a vertex in the vortex meets every
cycle of the nest at a trace junction. -/
theorem rim_walk_to_vortex_meets_nest {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hS : IsClosedSurface S) {n : ℕ} (C : R.Nest n) {a c : V} (p : G.Walk a c)
    (ha : a ∈ Ω.bar) (hc : R.point c ∈ R.vortex) (i : Fin n) :
    (twWalkVertices p ∩ (C.cycle i).vertices).Nonempty := by
  let D := R.rendition.dec.drawing
  have haBd : a ∈ R.rendition.dec.boundary R.rendition.disk := R.rendition.rim ▸ ha
  by_contra hNo
  have hAvoid (v : V) (hv : v ∈ p.support) : R.point v ∉ discBd (C.disk i) := by
    intro hvBd
    obtain ⟨j, hj⟩ := (grounded_trace_vertex_mem_iff (C.cycle i) v).mp (C.trace i ▸ hvBd)
    exact hNo ⟨v, hv, hj ▸ junction_mem_cycle (C.cycle i) j⟩
  have hBd : discBd (C.disk i) ∩ D.support ⊆ range D.point :=
    (C.trace i ▸ (C.cycle i).trace_drawn_nodes).trans (image_subset_range _ _)
  have haDisk := walk_start_mem_disc_of_avoids_boundary hS D (C.disk_closed i) hBd p
    (C.surrounds i hc) hAvoid
  exact (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) (C.disk_closed i) (C.disk_le i)
    ⟨haDisk, hAvoid a p.start_mem_support⟩).2 haBd

/-- Every walk from the rendition rim using a vortex edge meets every
cycle of the nest at a trace junction. -/
theorem rim_walk_using_vortex_meets_nest {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hS : IsClosedSurface S) {n : ℕ} (C : R.Nest n) {a c : V} (p : G.Walk a c)
    (ha : a ∈ Ω.bar) {e : G.edgeSet} (heV : e ∈ R.rendition.dec.cellEdges R.vortex)
    (he : e.val ∈ p.edges) (i : Fin n) :
    (twWalkVertices p ∩ (C.cycle i).vertices).Nonempty := by
  classical
  let u := e.val.out.1
  have hu := Sym2.out_fst_mem e.val
  have huP := Walk.mem_support_of_mem_edges he hu
  have huV : R.point u ∈ R.vortex := heV ((R.rendition.dec.drawing.line_vertices e u).mpr hu)
  obtain ⟨v, hv, hi⟩ := rim_walk_to_vortex_meets_nest hS C (p.takeUntil u huP) ha huV i
  exact ⟨v, p.support_takeUntil_subset_support huP hv, hi⟩

/-- A path with both ends outside a tight noose and an edge inside it has
distinct first and last contacts, both on the boundary. The index bounds
also retain the ownership of the entire section between the contacts. -/
theorem exists_first_last_noose_contacts {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWCrossingDrawing S G)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hBd : discBd Δ ∩ D.support ⊆ range D.point)
    {a b : V} (p : G.Walk a b) (ha : D.point a ∉ Δ) (hb : D.point b ∉ Δ)
    {e : G.edgeSet} (he : e.val ∈ p.edges) (hIn : D.line e ⊆ Δ) :
    ∃ l r : ℕ, 0 < l ∧ l < r ∧ r < p.length ∧
      D.point (p.getVert l) ∈ discBd Δ ∧ D.point (p.getVert r) ∈ discBd Δ ∧
      ∀ i ≤ p.length, D.point (p.getVert i) ∈ Δ → i ∈ Icc l r := by
  classical
  let P (i : ℕ) := D.point (p.getVert i) ∈ Δ
  obtain ⟨⟨u, v⟩, huv⟩ := Sym2.mk_surjective e.val
  obtain ⟨k, hk, hEdge⟩ := (p.mk_mem_edges_iff_exists).mp (huv.symm ▸ he)
  have heq : s(p.getVert k, p.getVert (k + 1)) = e.val := hEdge.trans huv
  have hkIn : P k := hIn ((D.line_vertices e _).mpr (heq ▸ Sym2.mem_iff.mpr (Or.inl rfl)))
  have hkNext : P (k + 1) :=
    hIn ((D.line_vertices e _).mpr (heq ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
  have hExists : ∃ i, P i := ⟨k, hkIn⟩
  let l := Nat.find hExists
  let r := Nat.findGreatest P p.length
  have hl : P l := Nat.find_spec hExists
  have hr : P r := Nat.findGreatest_spec hk.le hkIn
  have hlk : l ≤ k := Nat.find_min' hExists hkIn
  have hkr : k + 1 ≤ r := Nat.le_findGreatest hk hkNext
  have hrLe : r ≤ p.length := Nat.findGreatest_le _
  have hlPos : 0 < l := Nat.pos_of_ne_zero fun h => ha (by simpa [P, h] using hl)
  have hrLt : r < p.length := hrLe.lt_of_ne fun h => hb (by simpa [P, h] using hr)
  have hContact {x y : V} (hxy : G.Adj x y) (hx : D.point x ∉ Δ) (hy : D.point y ∈ Δ) :
      D.point y ∈ discBd Δ := by
    by_contra hyBd
    refine hx (walk_start_mem_disc_of_avoids_boundary hS D hΔ hBd (Walk.cons hxy Walk.nil) hy ?_)
    intro v hv
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact fun h => hx (discBd_subset _ h)
    · exact hyBd
  have hlOut : ¬ P (l - 1) := Nat.find_min hExists (by omega)
  have hrOut : ¬ P (r + 1) := Nat.findGreatest_is_greatest r.lt_succ_self hrLt
  have hlEq : l - 1 + 1 = l := by omega
  have hAdj := p.adj_getVert_succ (i := l - 1) (by omega)
  rw [hlEq] at hAdj
  exact ⟨l, r, hlPos, by omega, hrLt, hContact hAdj hlOut hl,
    hContact (p.adj_getVert_succ hrLt).symm hrOut hr,
    fun i hi h => ⟨Nat.find_min' hExists h, Nat.le_findGreatest hi h⟩⟩

/-- An edge meeting the interior of a noose disc away from the nodes
has both ends in the noose disc. -/
theorem edge_ends_in_disc_of_open_arc_meets {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWCrossingDrawing S G)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hBd : discBd Δ ∩ D.support ⊆ range D.point)
    (e : G.edgeSet) (hMeet : ((D.line e \ range D.point) ∩ Δ).Nonempty) : D.line e ⊆ Δ := by
  obtain ⟨⟨x,y⟩,hxy⟩ := e
  let e : G.edgeSet := ⟨s(x,y), hxy⟩
  have hLine := D.ends e (x := x) (y := y) rfl
  have hEq : D.line e \ range D.point = D.line e \ {D.point x, D.point y} := by
    ext p
    refine ⟨fun ⟨hp, hn⟩ => ⟨hp, fun h => ?_⟩, fun ⟨hp, hn⟩ => ⟨hp, fun h => ?_⟩⟩
    · rcases h with rfl | rfl <;> exact hn (mem_range_self _)
    · obtain ⟨v,rfl⟩ := h
      exact hn ((Sym2.mem_iff.mp ((D.line_vertices e v).mp hp)).imp
        (congrArg D.point) (congrArg D.point))
  have hDis : Disjoint (D.line e \ range D.point) (discBd Δ) :=
    Set.disjoint_left.mpr fun p hp hb => hp.2 (hBd ⟨hb, Or.inr (mem_iUnion.mpr ⟨e, hp.1⟩)⟩)
  have hPre : IsPreconnected (D.line e \ range D.point) := hEq ▸ hLine.isPreconnected_diff
  rcases hΔ.side (fun z => (hS.2.2 z).isManifoldPoint) hPre hDis with hIn | hOut
  · exact GM07.line_subset_of_inner hLine hΔ.isClosed (hEq ▸ hIn.trans (discInt_subset Δ))
  · exact (not_nonempty_iff_eq_empty.mpr hOut.inter_eq hMeet).elim

private theorem walk_drawing_meets_disc_at_end {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWCrossingDrawing S G)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hBd : discBd Δ ∩ D.support ⊆ range D.point)
    {a b : V} (p : G.Walk a b) (hOutside : ∀ v ∈ p.support, v ≠ b → D.point v ∉ Δ) :
    walkDrawing D p ∩ Δ ⊆ {D.point b} := by
  rintro z ⟨hZ,hzΔ⟩
  have hPoint (v : V) (hv : v ∈ p.support) (he : D.point v = z) : z = D.point b := by
    have h := not_not.mp fun h => hOutside v hv h (he.symm ▸ hzΔ)
    exact he.symm.trans (congrArg D.point h)
  rcases mem_walkDrawing D p hZ with ⟨v,hv,he⟩ | ⟨e,he,hzE⟩
  · exact hPoint v hv he
  · by_cases hV : z ∈ range D.point
    · obtain ⟨v, rfl⟩ := hV
      exact hPoint v (Walk.mem_support_of_mem_edges he ((D.line_vertices e v).mp hzE)) rfl
    · have hE := edge_ends_in_disc_of_open_arc_meets hS D hΔ hBd e ⟨z, ⟨hzE, hV⟩, hzΔ⟩
      obtain ⟨⟨x,y⟩,hxy⟩ := e
      let e : G.edgeSet := ⟨s(x,y),hxy⟩
      have hL := D.ends e rfl
      have hx := not_not.mp fun h => hOutside x (p.fst_mem_support_of_mem_edges he) h
        (hE hL.left_mem)
      have hy := not_not.mp fun h => hOutside y (p.snd_mem_support_of_mem_edges he) h
        (hE hL.right_mem)
      exact ((G.mem_edgeSet.mp hxy).ne (hx.trans hy.symm)).elim

/-- In the clean exterior of a tight disc, a linkage ending at its
boundary gives disjoint compact connected sets with the same endpoints.
Each set meets the inner disc only at its own terminal. -/
theorem exists_clean_exterior_arms {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point) {m : ℕ}
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary Δ) m)
    (hOut : ∀ i v, v ∈ (L.path i).support → v ≠ L.last i → R.point v ∉ Δ) :
    ∃ A : Fin m → Set S,
      (∀ i, IsCompact (A i) ∧ IsConnected (A i) ∧ A i ⊆ R.rendition.disk ∧
        R.point (L.first i) ∈ A i ∧ R.point (L.last i) ∈ A i ∧
        A i ∩ Δ ⊆ {R.point (L.last i)}) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, A i = walkDrawing R.rendition.dec.drawing (L.path i) := by
  let D := R.rendition.dec.drawing
  let A (i : Fin m) := walkDrawing D (L.path i)
  have hMeet (i : Fin m) : A i ∩ Δ ⊆ {R.point (L.last i)} :=
    walk_drawing_meets_disc_at_end hS D hΔ hBd (L.path i) (hOut i)
  refine ⟨A, fun i => ?_, (fun i j hij => ?_), fun _ => rfl⟩
  · obtain ⟨hF,hL,hC,hCon,hSub⟩ := walkDrawing_properties D (L.path i)
    exact ⟨hC,hCon,hSub.trans R.rendition.drawing_le,hF,hL,hMeet i⟩
  · refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    have hL := Set.disjoint_left.mp (L.disjoint hij)
    rcases mem_walkDrawing D (L.path i) hz₁ with ⟨x,hx,rfl⟩ | ⟨e,he,hzE⟩
    · rcases mem_walkDrawing D (L.path j) hz₂ with ⟨y,hy,he⟩ | ⟨f,hf,hzF⟩
      · exact hL hx (D.point.injective he ▸ hy)
      · exact hL hx (Walk.mem_support_of_mem_edges hf ((D.line_vertices _ _).mp hzF))
    · rcases mem_walkDrawing D (L.path j) hz₂ with ⟨y,hy,rfl⟩ | ⟨f,hf,hzF⟩
      · exact hL (Walk.mem_support_of_mem_edges he ((D.line_vertices _ _).mp hzE)) hy
      · have hne : e ≠ f := by
          rintro rfl
          exact hL (Walk.mem_support_of_mem_edges he (Sym2.out_fst_mem _))
            (Walk.mem_support_of_mem_edges hf (Sym2.out_fst_mem _))
        have hz : z ∉ range R.point := by
          rintro ⟨v,rfl⟩
          exact hL (Walk.mem_support_of_mem_edges he ((D.line_vertices _ _).mp hzE))
            (Walk.mem_support_of_mem_edges hf ((D.line_vertices _ _).mp hzF))
        have hv := (crossing_edges_mem_vortex hClean hne hzE hzF hz).1 hzE
        have heq : z = R.point (L.last i) := hMeet i ⟨hz₁, hV hv⟩
        exact hz ⟨_, heq.symm⟩

end Paper2.ExtTW2022
