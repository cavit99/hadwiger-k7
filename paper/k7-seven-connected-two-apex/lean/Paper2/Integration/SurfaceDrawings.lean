module

public import Paper2.ExtDT2014
public import Paper2.HandoffLifting
public import Paper2.HighTangle.External
public import GraphMinor.GM16.GraphIsoEdgeEnds
import GraphMinor.GM14.Section3b

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface SimpleGraph Set

/-- Convert a labelled drawing to a graph drawing, preserving its vertex
labels and the identity of every edge, including parallel edges. -/
def graphDrawingOfIncidence {S V E : Type} [TopologicalSpace S] {G : Graph V E}
    (D : Drawing S) (vertex : G.vertexSet ≃ D.V) (edge : G.edgeSet ≃ D.E)
    (incident : ∀ v e, (vertex v).val ∈ closure (edge e).val ↔ G.Inc e.val v.val) :
    GraphDrawing G S where
  drawing := D
  iso := ⟨vertex, edge, GM16.isLink_iff_of_edge_ends (P := G) (Q := D.toGraph) vertex edge (by
    intro e
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet e.property
    let a : G.vertexSet := ⟨x, h.left_mem⟩
    let b : G.vertexSet := ⟨y, h.right_mem⟩
    refine ⟨a, b, h, (edge e).property, (vertex a).property, (vertex b).property, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzV⟩
      let c := vertex.symm ⟨z, hzV⟩
      have hc : vertex c = ⟨z, hzV⟩ := vertex.apply_symm_apply _
      have hz' : (vertex c).val ∈ closure (edge e).val := by rwa [hc]
      rcases ((incident c e).mp hz').eq_or_eq_of_isLink h with hc' | hc'
      · rw [show z = (vertex a).val from congrArg Subtype.val (hc.symm.trans
          (congrArg vertex (Subtype.ext hc')))]
        exact mem_insert _ _
      · rw [show z = (vertex b).val from congrArg Subtype.val (hc.symm.trans
          (congrArg vertex (Subtype.ext hc')))]
        exact mem_insert_of_mem _ rfl
    · rintro (rfl | hz)
      · exact ⟨(incident a e).mpr h.inc_left, (vertex a).property⟩
      · rw [mem_singleton_iff] at hz
        exact hz.symm ▸ ⟨(incident b e).mpr h.inc_right, (vertex b).property⟩)⟩

def simpleGraphDrawingOfIncidence {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
    (D : Drawing S) (vertex : V ≃ D.V) (edge : G.edgeSet ≃ D.E)
    (incident : ∀ v e, (vertex v).val ∈ closure (edge e).val ↔ v ∈ e.val) :
    GraphDrawing (Graph.ofSimpleGraph G) S :=
  graphDrawingOfIncidence D ((Equiv.Set.univ V).trans vertex) edge (by
    intro v e
    change (vertex v.val).val ∈ closure (edge e).val ↔ (Graph.ofSimpleGraph G).Inc e.val v.val
    rw [incident v.val e]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp h
      exact ⟨y, hy, e.property⟩
    · rintro ⟨y, hy⟩
      rw [Graph.ofSimpleGraph_isLink] at hy
      exact Sym2.mem_iff_exists.mpr ⟨y, hy.1⟩)

/-- The face-width transfer in Section 3, using the normal-curve formulation
with `subBd` and preserving the host's labels. -/
theorem dt2014_23_of_labelled_drawings {S U : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedSurface S) (hns : ¬ IsSphere S) {F : SimpleGraph U}
    (D : GraphDrawing (Graph.ofSimpleGraph F) S) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {V E : Type} {G : Graph V E} (C : GraphDrawing G S),
      (∀ W : Set S, IsOArc W → C.drawing.IsNormal W → (W ∩ C.drawing.V).ncard < r →
        ∃ Δ, IsClosedDisc Δ ∧ subBd Δ = W) → IsMinor F G.toSimpleGraph := by
  obtain ⟨r, hr, h⟩ := ExtDT2014.DT2014_23_labelled hS hns F D
  exact ⟨r, hr, fun C hw => h _ C (ExtDT2014.hasFaceWidthAtLeast_of_frontier hS _ hw)⟩

theorem dt2014_26 : HighTangle.DT2014_far_edge := by
  intro S _ _ hS H θ T d hθ hmetric a ha
  let : ConnectedSpace S := hmetric.1.1.1
  exact ExtDT2014.DT2014_26_of_large_order hS hmetric hθ ha

/-- Transport each rooted branch set from drawing vertices to host vertices. -/
theorem dt2014_27 : HighTangle.DT2014_27 := by
  intro S _ _ hS U _ H D
  by_cases hconn : ConnectedSpace S
  · let := hconn
    obtain ⟨r, hr, h⟩ := ExtDT2014.DT2014_27 hS
      (simpleGraphDrawingOfIncidence D.drawing D.vertex D.edge D.incident)
    refine ⟨r, hr, ?_⟩
    intro V _ G C θ T d hm hθ k leaves roots hfar
    let R := range leaves
    let e : Fin k ≃ R := Equiv.ofInjective leaves leaves.injective
    let f (v : R) := C.vertex (roots (e.symm v))
    obtain ⟨M, hM⟩ := h C.drawing θ T d hm hθ R f
      (fun u v huv => hfar (e.symm.injective.ne huv))
    let original : (Graph.ofSimpleGraph G).toSimpleGraph ≃g G :=
      { toEquiv := Equiv.Set.univ V
        map_rel_iff' := by
          intro u v
          constructor
          · intro hadj
            exact ⟨fun he => hadj.ne (congrArg Subtype.val he),
              (Graph.ofSimpleGraph_adj_iff _ _).mpr hadj⟩
          · rintro ⟨_, hadj⟩
            exact (Graph.ofSimpleGraph_adj_iff _ _).mp hadj }
    let label : C.drawing.toGraph.toSimpleGraph ≃g G := (ExtDT2014.simpleIsoOfGraphIso
      (simpleGraphDrawingOfIncidence C.drawing C.vertex C.edge C.incident).iso).symm.trans
        original
    refine ⟨M.comp (MinorModel.ofHom label.toHom label.injective), fun i => ?_⟩
    have hi := hM (e i)
    simp only [f, e.symm_apply_apply] at hi
    refine ⟨C.vertex (roots i), hi, ?_⟩
    change roots i = C.vertex.symm (C.vertex (roots i))
    exact (C.vertex.symm_apply_apply _).symm
  · refine ⟨1, le_rfl, ?_⟩
    intro V _ G C θ T d hmetric
    exact (hconn hmetric.1.1.1).elim

theorem dt2014_33 : HighTangle.DT2014_zone := by
  intro S _ _ hS H θ T d hmetric a ha t ht hθ
  let : ConnectedSpace S := hmetric.1.1.1
  obtain ⟨_, Λ, _, _, _, _, _, hzone, hins⟩ := ExtDT2014.DT2014_33 hS hmetric ha ht hθ
  exact ⟨Λ, hzone, hins⟩

theorem dt2014_34 : HighTangle.DT2014_clear := by
  intro S _ _ hS H θ t T d hmetric hθ a Λ hzone
  obtain ⟨T', d', hclear, _⟩ := GM14.theorem_3_2_proof hS hmetric.1.1.1 hθ hmetric hzone
  exact ⟨T', d', hclear⟩

end Paper2.Integration
