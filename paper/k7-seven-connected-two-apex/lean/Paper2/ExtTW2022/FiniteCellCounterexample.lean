module

public import Paper2.ExtTW2022.FiniteCellExampleGraph
public import Paper2.ExtTW2022.FiniteCellStatements
import Paper2.Surfaces.TWCropPreparation
import GraphMinor.GM14.Section8
import Mathlib.Data.List.Flatten

/-!
# A counterexample to the finite-cell form of Lemma 28

The example fits in a plane chart of the sphere. Take the outer disc of
radius three and the concentric vortex disc of radius one. The four rim
vertices, in order, are three times the four unit vectors
`-I, -1, I, 1`, and the vortex ports are the unit vectors themselves.
Use the four radius-one discs centred at twice the corresponding unit
vectors as cells for the arms. Their centres are at distance at least
`2√2` from one another. Each arm cell is tangent to the outer disc at
its rim vertex and to the vortex at its port. In the first three
arm cells, draw the straight spoke from rim to port.

In the fourth arm cell, centred at `(2,0)`, place vertex 8 at
`(2,1)` and vertex 9 at `(3/2,3/4)`. Draw the port edge from 7 to 8
and the rim edge from 3 to 9 as straight segments. They intersect at
`(5/3,2/3)`, in the interior of both segments. The cell has three
contacts, namely 3, 7 and 8. Vertex 9 is internal to the cell. There
is no edge in the vortex. The only other edges form the four-cycle
on the outer rim.

To place the cells of the four rim edges, apply the collar
construction `exists_tw_collar_cells` to the four consecutive arcs
of the outer circle, with prescribed cycle disk the outer disc.
Take the union of the four arm cells and the vortex disc as the
forbidden set. Each prescribed arc meets it only at its two endpoints.
Choose each rim cell's tie-breaker on the strip to the outer circle.
The four new edge cells and their strips are disjoint except at
adjacent ends and avoid the arm cells and vortex away from the rim
vertices. For each of the three two-contact arm cells, choose either
boundary component as its tie-breaker. The rim edges are drawn along
the inner chords supplied by the collar construction. The prescribed
arcs form the trace of the outer cycle and cover the outer circle.
The resulting nest has `n = 1`. Take `θ = 2`.

The first three geometric arms are their spoke segments. The fourth
is the union of the two crossing segments. They are pairwise disjoint
preconnected subsets of the drawing joining the outer rim to the
vortex. Removing the rim endpoint of an arm leaves it preconnected:
the one-ended segment is preconnected and in the fourth arm it still
meets the other segment at the crossing. Each off-rim vertex lies
on one of these four preconnected remainders, which also meets the
vortex. Every cell contains at most one rim edge. The vortex boundary
contains the four ports and the vortex has depth zero.

The graph linkage order is three. The boundary of a candidate
tightness disc must have at least four vertices. The unique cycle
vertex set is the rim. All grounded blocks of a cycle are single
edges and every nest disk contains all vertices, so no smaller
order-one nest exists. The two crossing edges in the fourth arm
connect their drawn arcs across the graph separation. A redrawing
step or a hypothesis on the drawing of small cells is needed to
exclude this example. The implications below verify the obstruction
from the stated geometric facts.
-/

public section

namespace Paper2.ExtTW2022.FiniteCellExample

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- An edgeless cell has depth zero in its boundary order. -/
theorem vortexDepthAtMost_zero_of_no_cell_edges {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} (D : TWDecomposition S G) {Δ : Set S} (hΔ : Δ ∈ D.cells)
    (hEdges : D.cellEdges Δ = ∅) : D.VortexDepthAtMost Δ 0 := by
  have hCircle := (D.closedDisc Δ hΔ).isOArc_discBd
  let f : D.cellVertices Δ → S := D.drawing.point ∘ Subtype.val
  let X : Set (D.cellVertices Δ) := Subtype.val ⁻¹' D.boundary Δ
  have hInjective : Function.Injective f := D.drawing.point.injective.comp Subtype.val_injective
  obtain ⟨Ω, hOrder, hNat⟩ := GM14.exists_natural_order_injOn hCircle
    (Set.toFinite X) hInjective.injOn (fun _ hx => hx)
  refine ⟨Ω, hOrder, hNat, ⊥, fun x y => ?_, ?_⟩
  · simp [hEdges]
  · intro A B _ _ hDis m L _
    by_contra hm
    let i : Fin m := ⟨0, by omega⟩
    have hEnds {x y : D.cellVertices Δ} (p : (⊥ : SimpleGraph (D.cellVertices Δ)).Walk x y) :
        x = y := by
      cases p with
      | nil => rfl
      | cons hadj _ => exact ((SimpleGraph.bot_adj _ _).mp hadj).elim
    exact Set.disjoint_left.mp hDis (L.first_mem i) ((hEnds (L.path i)).symm ▸ L.last_mem i)

private theorem grounded_junctions_eq_rim {S : Type} [TopologicalSpace S]
    {Ω : CyclicPerm (Fin 10)} {R : TWCylindricalRendition (S := S) graph Ω}
    (hOwn : ∀ Δ ∈ R.rendition.dec.cells,
      {e : graph.edgeSet | e ∈ R.rendition.dec.cellEdges Δ ∧ ∀ x ∈ e.val, x ∈ rim}.Subsingleton)
    (C : R.GroundedCycle) : range C.junction = rim := by
  have hRim := cycle_vertices_eq_rim C.isCycle
  have hBlock (i : Fin C.blocks) : List.Sublist (C.path i).edges C.cycle.edges := by
    rw [Walk.edges_eq_map_darts, Walk.edges_eq_map_darts, C.cycle_blocks]
    have hi : (C.path i).darts ∈ List.ofFn (fun j : Fin C.blocks => (C.path j).darts) :=
      (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩
    exact (List.sublist_flatten_of_mem hi).map Dart.edge
  have hOne (i : Fin C.blocks) : (C.path i).length = 1 := by
    have hSub (e : graph.edgeSet) (he : e.val ∈ (C.path i).edges) :
        e ∈ R.rendition.dec.cellEdges (C.cell i) ∧ ∀ x ∈ e.val, x ∈ rim := by
      exact ⟨C.path_in_cell i e he, fun x hx =>
        hRim ▸ (C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil).mpr
          ⟨e.val, (hBlock i).subset he, hx⟩⟩
    have hNodup := C.isCycle.isTrail.edges_nodup.sublist (hBlock i)
    have hLen := (C.path i).length_edges
    have hPos := C.path_nonempty i
    cases he : (C.path i).edges with
    | nil => simp [he] at hLen; omega
    | cons e es =>
      cases es with
      | nil => simpa [he] using hLen.symm
      | cons f fs =>
        have he' : e ∈ (C.path i).edges := he ▸ List.mem_cons_self
        have hf' : f ∈ (C.path i).edges := he ▸ List.mem_cons_of_mem _ List.mem_cons_self
        let a : graph.edgeSet := ⟨e, (C.path i).edges_subset_edgeSet he'⟩
        let b : graph.edgeSet := ⟨f, (C.path i).edges_subset_edgeSet hf'⟩
        have hEq : e = f := congrArg Subtype.val
          (hOwn (C.cell i) (C.cell_mem i) (hSub a he') (hSub b hf'))
        subst f
        rw [he] at hNodup
        exact ((List.nodup_cons.mp hNodup).1 List.mem_cons_self).elim
  have hPath (i : Fin C.blocks) :
      (C.path i).edges = [s(C.junction i, C.junction (C.next i))] := by
    have h := Walk.adj_of_length_eq_one (hOne i)
    have he : C.path i = h.toWalk := Walk.eq_of_length_le_one (hOne i).le (by simp)
    rw [he]
    rfl
  rw [← hRim]
  ext x
  change x ∈ range C.junction ↔ x ∈ C.cycle.support
  rw [C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (hBlock i).subset (hPath i ▸ List.mem_singleton.mpr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · rintro ⟨a, ha, hx⟩
    obtain ⟨i, hi⟩ := (C.mem_edges_iff a).mp ha
    rw [hPath, List.mem_singleton] at hi
    rcases Sym2.mem_iff.mp (hi ▸ hx) with h | h
    · exact ⟨i, h.symm⟩
    · exact ⟨C.next i, h.symm⟩

/-- The geometric conditions realised by the nine discs above imply
failure of both conclusions of Lemma 28. -/
theorem not_tight_and_no_smaller_nest {S : Type} [TopologicalSpace S]
    {Ω : CyclicPerm (Fin 10)} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) graph Ω) (C : R.Nest 1)
    (hRim : Ω.bar = rim) (hPorts : R.rendition.dec.boundary R.vortex = ports)
    (hOwn : ∀ Δ ∈ R.rendition.dec.cells,
      {e : graph.edgeSet | e ∈ R.rendition.dec.cellEdges Δ ∧ ∀ x ∈ e.val, x ∈ rim}.Subsingleton)
    (P : Fin 4 → Set S) (hP : ∀ i, IsPreconnected (P i)) (hSupport : ∀ i, P i ⊆ R.support)
    (hOut : ∀ i, (P i ∩ discBd R.rendition.disk).Nonempty)
    (hIn : ∀ i, (P i ∩ R.vortex).Nonempty)
    (hDisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hReach : ∀ x ∉ Ω.bar, ∃ A : Set S, IsPreconnected A ∧
      A ⊆ R.support \ R.point '' Ω.bar ∧ R.point x ∈ A ∧ (A ∩ R.vortex).Nonempty) :
    ¬ (R.IsTight 2 ∨ ∃ D : R.Nest 1, D.Smaller C) := by
  have hGrounded (Q : R.GroundedCycle) : range Q.junction = Ω.bar :=
    (grounded_junctions_eq_rim hOwn Q).trans hRim.symm
  rintro (hTight | ⟨D, i, hi, _⟩)
  · apply not_isTight_of_geometric_arms hS R P hP hSupport hOut hIn hDisj ?_ ?_ hTight
    · intro k L
      rw [hRim, hPorts] at L
      exact linkage_bound L
    · intro Z hHit
      rw [hRim, hPorts] at hHit
      exact separator_bound Z hHit
  · rw [nest_nodeCount_eq_of_geometric_reach hS hGrounded hReach D,
      nest_nodeCount_eq_of_geometric_reach hS hGrounded hReach C] at hi
    exact (Nat.lt_irrefl _) hi

/-- A realisation of the nine-disc example refutes the finite-cell statement. -/
theorem not_twLemma28_finiteCells_of_realisation {S : Type} [TopologicalSpace S] [T2Space S]
    {Ω : CyclicPerm (Fin 10)} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) graph Ω) (C : R.Nest 1)
    (hFin : R.rendition.dec.cells.Finite) (hC : C.IsRendition)
    (hEdges : R.rendition.dec.cellEdges R.vortex = ∅)
    (hRim : Ω.bar = rim) (hPorts : R.rendition.dec.boundary R.vortex = ports)
    (hOwn : ∀ Δ ∈ R.rendition.dec.cells,
      {e : graph.edgeSet | e ∈ R.rendition.dec.cellEdges Δ ∧ ∀ x ∈ e.val, x ∈ rim}.Subsingleton)
    (P : Fin 4 → Set S) (hP : ∀ i, IsPreconnected (P i)) (hSupport : ∀ i, P i ⊆ R.support)
    (hOut : ∀ i, (P i ∩ discBd R.rendition.disk).Nonempty)
    (hIn : ∀ i, (P i ∩ R.vortex).Nonempty)
    (hDisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hReach : ∀ x ∉ Ω.bar, ∃ A : Set S, IsPreconnected A ∧
      A ⊆ R.support \ R.point '' Ω.bar ∧ R.point x ∈ A ∧ (A ∩ R.vortex).Nonempty) :
    ¬ TWLemma28_finiteCells := by
  intro h
  unfold TWLemma28_finiteCells at h
  have hDepth := vortexDepthAtMost_zero_of_no_cell_edges R.rendition.dec R.vortex_mem hEdges
  obtain ⟨Ω', hBar, hOrder, H, hAdj, hBound⟩ := hDepth
  exact not_tight_and_no_smaller_nest hS R C hRim hPorts hOwn P hP hSupport hOut hIn hDisj hReach
    (h hS R C hFin (by decide) (by decide) (by decide) hC
      ⟨Ω', hBar, hOrder, H, hAdj, fun A B hA hB hAB m L hPath =>
        (hBound A B hA hB hAB m L hPath).trans (Nat.zero_le _)⟩)

end Paper2.ExtTW2022.FiniteCellExample
