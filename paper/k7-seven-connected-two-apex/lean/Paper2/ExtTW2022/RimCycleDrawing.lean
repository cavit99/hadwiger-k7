module

public import Paper2.Surfaces.TWCropPreparation
import GraphMinor.GM09.Section9
import GraphMinor.Surface.Crossing
import GraphMinor.Surface.SurfaceGraph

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

private def walkDrawing {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : TWCrossingDrawing S G) : {a b : V} → G.Walk a b → Set S
  | a, _, .nil => {D.point a}
  | _, _, .cons h p => D.line ⟨_, G.mem_edgeSet.mpr h⟩ ∪ walkDrawing D p

private theorem walkDrawing_properties {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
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

private theorem mem_walkDrawing {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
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

/-- Two disjoint arcs of the grounded rim cycle cannot join alternating
pairs on the boundary of the rendition disc. -/
theorem rim_cycle_walks_do_not_cross {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices ⊆ Ω.bar) {a c b d : V}
    (p : G.Walk a c) (q : G.Walk b d) (hp : ∀ e ∈ p.edges, e ∈ C.cycle.edges)
    (hq : ∀ e ∈ q.edges, e ∈ C.cycle.edges) (hDis : Disjoint (twWalkVertices p) (twWalkVertices q)) :
    ¬ Ω.Crosses a c b d := by
  intro hCross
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
    · exact Set.disjoint_left.mp hDis hu ((D.point.injective he) ▸ hv)
    · exact Set.disjoint_left.mp hDis hu (Walk.mem_support_of_mem_edges hf
        ((D.line_vertices f u).mp hzF))
  · rcases mem_walkDrawing D q hzQ with ⟨v, hv, rfl⟩ | ⟨f, hf, hzF⟩
    · exact Set.disjoint_left.mp hDis (Walk.mem_support_of_mem_edges he
        ((D.line_vertices e v).mp hzE)) hv
    · apply Set.disjoint_left.mp (rim_cycle_edge_arcs_disjoint C hRim (hp _ he) (hq _ hf) ?_) hzE hzF
      exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hDis
        (Walk.mem_support_of_mem_edges he hu) (Walk.mem_support_of_mem_edges hf hv)

end Paper2.ExtTW2022
