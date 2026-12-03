module

public import Paper2.ExtTW2022.CollarObstruction
public import Paper2.ExtTW2022.NooseSeparator

/-!
# Counterexample to the present formulation of TW Lemma 28

This is a written counterexample. The imported modules prove the local
strip obstruction and the noose separator argument in Lean. The geometric
construction below is given in prose.

Work in a round disc in a plane chart of the sphere. Set `θ = 2` and
`n = 1`. Take a smaller concentric disc for the vortex, and choose seven
distinct horizontal chords above the vortex. Their fourteen endpoints are
the rim vertices. The two sets of endpoints on the left and right are
disjoint segments of the rim order.

Make a rim cycle by joining consecutive rim vertices just inside the outer
circle. From each rim vertex draw two spokes ending on the vortex circle,
in a narrow angular sector about the radial segment from that vertex. Use
disjoint sectors for distinct rim vertices. The two spokes at a vertex meet
only there. Draw the rim cycle close enough to the outer circle that a rim
edge and a spoke meet only at their common end, if any. Equivalently one
can first draw the cycle arc in a collar and draw the spokes on its inner
side. Use the same inner side for the chords near their endpoints. Choose
the spokes and chords in general position away from their ends and put a
graph vertex at each intersection between a spoke and a chord. This gives
seven disjoint graph paths from the left rim segment to the right one,
each meeting the rim in just its two ends. At each subdivision vertex
attach a tiny triangle sharing only that vertex with the existing graph,
and add a pendant edge from it into the triangle. The triangles are
pairwise disjoint and lie in unused sectors at the subdivision vertices.

There are no edges in the vortex cell. Its 28 boundary vertices give it
depth zero. Outside it, use one closed two-contact disc per edge. These can
be taken as thin lenses with tapered ends, with the edge interiors in the
lens interiors. Take the pendant-edge lenses inside their triangles.
Choose the lenses at rim edges so that each has a strip to the
corresponding arc of the outer circle, with its outer side as tie-breaker.
All the lenses and the protected strips can be made disjoint except at
shared endpoint vertices and along the strip's paired lens side. In
particular the protected strips miss the non-rim edge lenses except
possibly at endpoints.

In the open complement of the vortex, the lenses and the protected strips
inside the outer circle, add a dense collection of pairwise disjoint empty
closed discs. To do this, enumerate a countable basis of the open
complement. In each nonempty basis open set that misses the discs already
chosen, insert a closed round disc contained in that open set. All the new
cells have zero contacts and none interferes with the given rim shifts.
For each non-rim edge lens either boundary side contains a point in the
interior of the outer disc off the protected strips. Such a point lies in
the interior of the closure of the union of all cells. Indeed, a small open
neighbourhood lies inside the outer disc off the protected strips, where
the old cells cover the points outside the open complement and the new
cells are dense in the complement. Either tie-breaker at that lens is
therefore blocked by `grounded_block_ne_of_accumulation`.

The given rim cycle and its protected strips give a rendition of a nest
of order one, with disk the entire outer disc. Every grounded cycle can
use only the rim edges. Each nongroundable edge has its open arc in its
own lens, so it cannot belong to another cell. The rim graph is a single
cycle, so every grounded cycle uses all its vertices, with one block per
edge. By `grounded_trace_vertex_mem_iff`, its trace contains the rim
vertices and no other vertices. The trace meets the drawing only at nodes,
by `GroundedCycle.trace_drawn_nodes`. Every non-rim vertex either is on
the vortex circle or has a walk to it avoiding the rim. Apply
`walk_start_mem_disc_of_avoids_boundary` to such a walk in any disk
surrounding the vortex whose boundary is a grounded trace. All vertices
lie in every such disk, and all vertices are nodes. Thus every order-one
nest has the same node count.

The first tightness alternative fails because one spoke from each rim
vertex gives fourteen disjoint rim-to-vortex paths. For the second
alternative, let `Δ` be a candidate and `X` its boundary vertex set.
The required linkage has distinct rim starts, so `|X| ≤ 14`. Its boundary
separates the rim from the vortex by `noose_meets_rim_vortex_walk`. The two
spokes at each rim vertex meet only at that vertex, and the spoke pairs
from distinct rim vertices are disjoint. By
`separator_eq_sources_of_two_arms`, `X` is precisely the rim. Each
triangle is therefore inside `Δ`: its perimeter misses the noose and
connects to the vortex by a walk avoiding the rim. Its bounded disc lies
in `Δ`, by the Jordan curve theorem in the outer disc's plane chart.
Thus the pendant-edge cell at each chord subdivision vertex is wholly
contained in `Δ`, and the union of vertex sets of wholly contained cells
includes all the chord subdivision vertices. The candidate tightness
witness also requires this union to contain the rim, so its induced graph
contains all seven chord paths. The order on the common boundary vertices
of the two nested discs is the same up to reversal. The left and right
segments therefore give a transaction of order seven in the inner society,
contradicting the required depth bound `3 * θ = 6`.

The obstruction uses the unrestricted set of cells and the existential
strip in the grounded-cycle definition. A finite cell-set hypothesis
excludes this construction. The construction already uses a Hausdorff
closed surface.
-/

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- If all grounded traces have precisely the rim as their vertex
contacts, and the off-rim vertices can reach the vortex off the rim,
every disk of every nest counts the same nodes. -/
theorem nest_nodeCount_eq_of_forced_rim
    {S V : Type} [TopologicalSpace S] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (hGrounded : ∀ C : R.GroundedCycle, range C.junction = Ω.bar)
    (hReach : ∀ x ∉ Ω.bar, ∃ y ∈ R.rendition.dec.boundary R.vortex,
      ∃ p : G.Walk x y, Disjoint (twWalkVertices p) Ω.bar)
    {n : ℕ} (D : R.Nest n) (i : Fin n) :
    D.nodeCount i = R.rendition.dec.nodes.ncard := by
  have hAll (v : V) : R.point v ∈ D.disk i := by
    have hTrace (x : V) : R.point x ∈ (D.cycle i).trace ↔ x ∈ Ω.bar := by
      rw [grounded_trace_vertex_mem_iff, hGrounded]
    by_cases hv : v ∈ Ω.bar
    · exact discBd_subset _ ((D.trace i).symm ▸ (hTrace v).mpr hv)
    · obtain ⟨y, hy, p, hp⟩ := hReach v hv
      have hbd : discBd (D.disk i) ∩ R.support ⊆ range R.point := by
        rw [D.trace i]
        exact (D.cycle i).trace_drawn_nodes.trans (image_subset_range _ _)
      have hyDisk : R.point y ∈ D.disk i := D.surrounds i (discBd_subset R.vortex hy)
      apply walk_start_mem_disc_of_avoids_boundary hS R.rendition.dec.drawing
        (D.disk_closed i) hbd p hyDisk
      intro x hx hxb
      exact Set.disjoint_left.mp hp hx ((hTrace x).mp (D.trace i ▸ hxb))
  have hVertices : R.rendition.dec.discVertices (D.disk i) = univ :=
    eq_univ_of_forall hAll
  rw [TWCylindricalRendition.Nest.nodeCount, hVertices, inter_univ]

end Paper2.ExtTW2022
