module

public import Paper2.ExtTW2022.CleanCells
import Paper2.ExtTW2022.FiniteCellCounterexample
import Paper2.ExtTW2022.NooseSeparator
import Paper2.Surfaces.TWCropPreparation

/-!
A spare contact of a clean cell can spoil the tightness condition on
the graph induced by the vertices of wholly enclosed cells.

The rim is the six-cycle on vertices 0 to 5. At each consecutive
pair (2i,2i+1), add a vertex 6+i adjacent to both rim vertices and
to two leaf ports 9+2i and 10+2i on the edgeless vortex. Place each
edge to a port in a three-contact cell whose spare contact is the
corresponding rim vertex. Place the edges from the rim to 6+i in
two-contact cells. Every edge is drawn without crossings, every
non-vortex cell has one edge, and the two-contact cells of the rim
have the outer circle as their trace. A minimum separator is forced
to be the three vertices 6+i. None of their incident cells can be
wholly enclosed by a disc whose boundary meets exactly those vertices.

For the geometric realisation, use three disjoint angular sectors
in a plane chart of the sphere. Use outer radius 3 and vortex radius
1. In the sector centred at angle α, put 6+i at radius 2 and angle α.
The rim vertices at angles α±ε are at radius 3, and their leaf ports
at the same angles are at radius 1. The two triangles with corners
given by the gate, one rim vertex and its port lie on opposite
sides of the ray through the gate. For 0 < ε < π/6, each triangle
lies in a supporting half-plane of the vortex disc, meeting it
only at its port. Draw the gate-to-port edge inside its triangle
except at its ends. Put a thin closed lens on the opposite side
of each triangle's gate-to-rim side, touching that side only at
its two ends, and draw the gate-to-rim edge through the lens.
The lenses can be confined to the respective half-sectors. For the
six rim cells, use the outer circle collar construction with the
triangles, lenses and vortex disc as the forbidden set.

The Lean implication below uses the resulting cell incidences.
-/

public section

namespace Paper2.ExtTW2022.CleanCellExample

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

abbrev V := Fin 15

def rimVertex (i : Fin 3) (j : Fin 2) : V := ⟨2 * i.val + j.val, by omega⟩
def gate (i : Fin 3) : V := ⟨6 + i.val, by omega⟩
def port (i : Fin 3) (j : Fin 2) : V := ⟨9 + 2 * i.val + j.val, by omega⟩

def rim : Set V := range fun ij : Fin 3 × Fin 2 => rimVertex ij.1 ij.2
def gates : Set V := range gate
def ports : Set V := range fun ij : Fin 3 × Fin 2 => port ij.1 ij.2

def edges : List (V × V) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),
   (0,6),(1,6),(6,9),(6,10),
   (2,7),(3,7),(7,11),(7,12),
   (4,8),(5,8),(8,13),(8,14)]

def graph : SimpleGraph V := fromRel fun x y => (x,y) ∈ edges

instance (x y : V) : Decidable (graph.Adj x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ ((x,y) ∈ edges ∨ (y,x) ∈ edges)))

private theorem rim_adj (i : Fin 3) (j : Fin 2) : graph.Adj (rimVertex i j) (gate i) := by decide +revert
private theorem port_adj (i : Fin 3) (j : Fin 2) : graph.Adj (gate i) (port i j) := by decide +revert

private theorem gate_injective : Function.Injective gate := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem gates_card : gates.ncard = 3 := by
  rw [gates,ncard_range_of_injective gate_injective,Nat.card_fin]

private theorem port_adj_iff (i : Fin 3) (j : Fin 2) (v : V) :
    graph.Adj (port i j) v ↔ v = gate i := by decide +revert

private theorem gate_adj_iff (i : Fin 3) (v : V) :
    graph.Adj (gate i) v ↔ v = rimVertex i 0 ∨ v = rimVertex i 1 ∨
      v = port i 0 ∨ v = port i 1 := by decide +revert

private theorem distinct_rim_port (i a : Fin 3) (j b : Fin 2) :
    rimVertex i j ≠ port a b := by decide +revert

private theorem vertex_cases : ∀ v : V, v ∈ rim ∨ v ∈ gates ∨ v ∈ ports := by
  intro v
  fin_cases v
  all_goals first
    | left; exact ⟨(0,0),rfl⟩
    | left; exact ⟨(0,1),rfl⟩
    | left; exact ⟨(1,0),rfl⟩
    | left; exact ⟨(1,1),rfl⟩
    | left; exact ⟨(2,0),rfl⟩
    | left; exact ⟨(2,1),rfl⟩
    | right; left; exact ⟨0,rfl⟩
    | right; left; exact ⟨1,rfl⟩
    | right; left; exact ⟨2,rfl⟩
    | right; right; exact ⟨(0,0),rfl⟩
    | right; right; exact ⟨(0,1),rfl⟩
    | right; right; exact ⟨(1,0),rfl⟩
    | right; right; exact ⟨(1,1),rfl⟩
    | right; right; exact ⟨(2,0),rfl⟩
    | right; right; exact ⟨(2,1),rfl⟩

private def arm (i : Fin 3) (j : Fin 2) : graph.Walk (rimVertex i j) (port i j) :=
  .cons (rim_adj i j) (.cons (port_adj i j) .nil)

private theorem arm_support (i : Fin 3) (j : Fin 2) :
    (arm i j).support = [rimVertex i j,gate i,port i j] := rfl

private theorem arm_isPath (i : Fin 3) (j : Fin 2) : (arm i j).IsPath := by
  rw [Walk.isPath_def,arm_support]
  revert i j
  decide

private theorem arm_between (i k : Fin 3) (j l : Fin 2) :
    i ≠ k → ∀ v, v ∈ (arm i j).support → v ∉ (arm k l).support := by
  simp only [arm_support]
  revert i k j l
  decide

private theorem arm_same (i : Fin 3) : ∀ v, v ∈ (arm i 0).support →
    v ∈ (arm i 1).support → v = gate i := by
  simp only [arm_support]
  revert i
  decide

private theorem hits_gates {x y : V} (hx : x ∈ rim) (hy : y ∈ ports) (p : graph.Walk x y) :
    (twWalkVertices p ∩ gates).Nonempty := by
  obtain ⟨⟨i,j⟩,rfl⟩ := hx
  obtain ⟨⟨k,l⟩,rfl⟩ := hy
  obtain ⟨w,hadj,q,hq⟩ := Walk.exists_eq_cons_of_ne (distinct_rim_port i k j l).symm p.reverse
  have hw := (port_adj_iff k l w).mp hadj
  subst w
  refine ⟨gate k,?_,mem_range_self k⟩
  change gate k ∈ p.support
  rw [← List.mem_reverse,← Walk.support_reverse,hq]
  exact List.mem_cons_of_mem _ q.start_mem_support

private theorem separator_eq_gates {Z : Set V} (hSize : Z.ncard ≤ 3)
    (hHit : ∀ i j, (twWalkVertices (arm i j) ∩ Z).Nonempty) : Z = gates := by
  classical
  choose f hf using fun i => hHit i 0
  have hInj : Function.Injective f := by
    intro i k he
    by_contra hn
    exact arm_between i k 0 0 hn _ (hf i).1 (he.symm ▸ (hf k).1)
  have hRange : range f = Z := by
    apply Set.eq_of_subset_of_ncard_le (range_subset_iff.mpr fun i => (hf i).2)
    rwa [ncard_range_of_injective hInj,Nat.card_fin]
  suffices hSub : gates ⊆ Z by
    exact (Set.eq_of_subset_of_ncard_le hSub (gates_card.symm ▸ hSize)).symm
  rintro v ⟨i,rfl⟩
  obtain ⟨w,hw,hwZ⟩ := hHit i 1
  obtain ⟨k,hk⟩ := hRange.symm ▸ hwZ
  have hki : k = i := by
    by_contra hn
    exact arm_between k i 0 1 hn _ (hf k).1 (hk.symm ▸ hw)
  subst k
  exact arm_same i w (hk ▸ (hf i).1) hw ▸ hwZ

private theorem linkage_card_le_three {m : ℕ} (L : TWLinkage graph rim ports m) : m ≤ 3 := by
  classical
  choose f hf using fun i => hits_gates (L.first_mem i) (L.last_mem i) (L.path i)
  let f' (i : Fin m) : gates := ⟨f i,(hf i).2⟩
  have hInj : Function.Injective f' := by
    intro i j h
    by_contra hn
    have he : f i = f j := congrArg Subtype.val h
    exact Set.disjoint_left.mp (L.disjoint hn) (hf i).1 (he.symm ▸ (hf j).1)
  have hLe := Nat.card_le_card_of_injective f' hInj
  rwa [Nat.card_fin,Nat.card_coe_set_eq,gates_card] at hLe

private theorem port_not_on_cycle {a : V} {p : graph.Walk a a} (hp : p.IsCycle)
    (i : Fin 3) (j : Fin 2) : port i j ∉ p.support := by
  intro h
  let q := p.rotate (port i j) h
  have hq : q.IsCycle := (Walk.isCycle_rotate h).mpr hp
  exact hq.snd_ne_penultimate
    (((port_adj_iff i j _).mp (q.adj_snd hq.not_nil)).trans
      ((port_adj_iff i j _).mp (q.adj_penultimate hq.not_nil).symm).symm)

private theorem rim_of_gate_on_cycle {a : V} {p : graph.Walk a a} (hp : p.IsCycle)
    (i : Fin 3) (h : gate i ∈ p.support) :
    rimVertex i 0 ∈ p.support ∧ rimVertex i 1 ∈ p.support := by
  let q := p.rotate (gate i) h
  have hq : q.IsCycle := (Walk.isCycle_rotate h).mpr hp
  have hs : q.snd ∈ p.support := by
    exact (p.mem_support_rotate_iff (gate i) h).mp (q.getVert_mem_support 1)
  have ht : q.penultimate ∈ p.support := by
    exact (p.mem_support_rotate_iff (gate i) h).mp (q.getVert_mem_support (q.length - 1))
  have ha := (gate_adj_iff i q.snd).mp (q.adj_snd hq.not_nil)
  have hb := (gate_adj_iff i q.penultimate).mp (q.adj_penultimate hq.not_nil).symm
  have hAvoid {v : V} (hv : v ∈ p.support) : v ≠ port i 0 ∧ v ≠ port i 1 :=
    ⟨fun he => port_not_on_cycle hp i 0 (he ▸ hv),fun he => port_not_on_cycle hp i 1 (he ▸ hv)⟩
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    first
    | exact ((hAvoid hs).1 ha).elim
    | exact ((hAvoid hs).2 ha).elim
    | exact ((hAvoid ht).1 hb).elim
    | exact ((hAvoid ht).2 hb).elim
    | exact (hq.snd_ne_penultimate (ha.trans hb.symm)).elim
    | exact ⟨ha ▸ hs,hb ▸ ht⟩
    | exact ⟨hb ▸ ht,ha ▸ hs⟩

private theorem grounded_vertices_eq_boundary {S : Type} [TopologicalSpace S]
    {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) graph Ω}
    (hSingle : ∀ D ∈ R.rendition.dec.cells, D ≠ R.vortex →
      (R.rendition.dec.cellEdges D).Subsingleton)
    (C : R.GroundedCycle) {Δ : Set S} (hTrace : discBd Δ = C.trace) :
    C.vertices = R.rendition.dec.boundary Δ := by
  have hBlock (i : Fin C.blocks) : List.Sublist (C.path i).edges C.cycle.edges := by
    rw [Walk.edges_eq_map_darts,Walk.edges_eq_map_darts,C.cycle_blocks]
    have hi : (C.path i).darts ∈ List.ofFn (fun j : Fin C.blocks => (C.path j).darts) :=
      (List.mem_ofFn' _ _).mpr ⟨i,rfl⟩
    exact (List.sublist_flatten_of_mem hi).map Dart.edge
  have hLength (i : Fin C.blocks) : (C.path i).length = 1 := by
    have hNodup := C.isCycle.isTrail.edges_nodup.sublist (hBlock i)
    have hLen := (C.path i).length_edges
    have hPos := C.path_nonempty i
    have hCell := hSingle (C.cell i) (C.cell_mem i)
      (fun h => C.cell_small i (h.symm ▸ R.isVortex))
    cases he : (C.path i).edges with
    | nil => simp [he] at hLen; omega
    | cons e es =>
      cases es with
      | nil => simpa [he] using hLen.symm
      | cons f fs =>
        have he' : e ∈ (C.path i).edges := he ▸ List.mem_cons_self
        have hf' : f ∈ (C.path i).edges := he ▸ List.mem_cons_of_mem _ List.mem_cons_self
        let a : graph.edgeSet := ⟨e,(C.path i).edges_subset_edgeSet he'⟩
        let b : graph.edgeSet := ⟨f,(C.path i).edges_subset_edgeSet hf'⟩
        have hEq : e = f := congrArg Subtype.val (hCell
          (C.path_in_cell i a he') (C.path_in_cell i b hf'))
        subst f
        rw [he] at hNodup
        exact ((List.nodup_cons.mp hNodup).1 List.mem_cons_self).elim
  exact C.vertices_eq_boundary_of_single_edges hLength hTrace

private theorem nest_count_full {S : Type} [TopologicalSpace S] [T2Space S]
    {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) graph Ω} (hS : IsClosedSurface S)
    (hRim : Ω.bar = rim) (hPorts : R.rendition.dec.boundary R.vortex = ports)
    (hSingle : ∀ D ∈ R.rendition.dec.cells, D ≠ R.vortex →
      (R.rendition.dec.cellEdges D).Subsingleton)
    {n : ℕ} (N : R.Nest n) (i : Fin n) :
    N.nodeCount i = R.rendition.dec.nodes.ncard := by
  let C := N.cycle i
  have hBd := C.trace_drawn_nodes
  rw [← N.trace i] at hBd
  have hBoundary := grounded_vertices_eq_boundary hSingle C (N.trace i)
  have hOn {x : V} (h : R.point x ∈ discBd (N.disk i)) : x ∈ C.vertices :=
    hBoundary.symm ▸ h
  have hRims (k : Fin 3) (j : Fin 2) : rimVertex k j ∈ C.vertices := by
    obtain ⟨v,hv,hHit⟩ := noose_meets_rim_vortex_walk hS R (N.disk_closed i) (N.disk_le i)
      (N.surrounds i) hBd (hRim.symm ▸ mem_range_self (k,j))
      (hPorts.symm ▸ mem_range_self (k,j)) (arm k j)
    change v ∈ (arm k j).support at hv
    rw [arm_support] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hOn hHit
    · have hBoth := rim_of_gate_on_cycle C.isCycle k (hOn hHit)
      fin_cases j
      · exact hBoth.1
      · exact hBoth.2
    · exact (port_not_on_cycle C.isCycle k j (hOn hHit)).elim
  have hAll (x : V) : R.point x ∈ N.disk i := by
    rcases vertex_cases x with ⟨⟨k,j⟩,rfl⟩ | ⟨k,rfl⟩ | ⟨⟨k,j⟩,rfl⟩
    · exact discBd_subset _ (show rimVertex k j ∈ R.rendition.dec.boundary (N.disk i) from
        hBoundary ▸ hRims k j)
    · have hpV : R.point (port k 0) ∈ R.vortex :=
        discBd_subset _ (show port k 0 ∈ R.rendition.dec.boundary R.vortex from hPorts.symm ▸ mem_range_self (k,0))
      by_contra hn
      apply hn
      apply walk_start_mem_disc_of_avoids_boundary hS R.rendition.dec.drawing (N.disk_closed i)
        (hBd.trans (image_subset_range _ _)) (port_adj k 0).toWalk (N.surrounds i hpV)
      intro v hv hb
      simp only [Adj.toWalk,Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact hn (discBd_subset _ hb)
      · exact port_not_on_cycle C.isCycle k 0 (hOn hb)
    · exact N.surrounds i (discBd_subset _
        (show port k j ∈ R.rendition.dec.boundary R.vortex from hPorts.symm ▸ mem_range_self (k,j)))
  rw [TWCylindricalRendition.Nest.nodeCount,
    show R.rendition.dec.discVertices (N.disk i) = univ from eq_univ_of_forall hAll,inter_univ]

/-- The clean-cell realisation described above refutes the version
which only adds crossing-freeness of each non-vortex cell. -/
theorem not_twLemma28_cleanFiniteCells_of_realisation {S : Type} [TopologicalSpace S] [T2Space S]
    {Ω : CyclicPerm V} (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) graph Ω)
    (N : R.Nest 1) (hN : N.IsRendition) (hFin : R.rendition.dec.cells.Finite)
    (hRim : Ω.bar = rim) (hPorts : R.rendition.dec.boundary R.vortex = ports)
    (hNoEdges : R.rendition.dec.cellEdges R.vortex = ∅)
    (hSingle : ∀ D ∈ R.rendition.dec.cells, D ≠ R.vortex →
      (R.rendition.dec.cellEdges D).Subsingleton)
    (hSpare : ∀ D ∈ R.rendition.dec.cells, gate 0 ∈ R.rendition.dec.cellVertices D →
      (R.rendition.dec.cellVertices D ∩ rim).Nonempty) :
    ¬ TWLemma28_cleanFiniteCells := by
  intro h
  have hClean : HasCleanCells R := fun D hD hne => isCleanCell_of_subsingleton_edges (hSingle D hD hne)
  obtain ⟨Ψ,hBar,hOrder,H,hGraph,hDepth⟩ := FiniteCellExample.vortexDepthAtMost_zero_of_no_cell_edges
    R.rendition.dec R.vortex_mem hNoEdges
  have hTwo : R.rendition.dec.VortexDepthAtMost R.vortex 2 := by
    exact ⟨Ψ,hBar,hOrder,H,hGraph,fun A B hA hB hd m L hL =>
      (hDepth A B hA hB hd m L hL).trans (by decide)⟩
  rcases h hS R N hFin hClean (by decide) (by decide) (by decide) hN hTwo with hTight | ⟨M,i,hLess,_⟩
  · rcases hTight with ⟨Z,hSize,hHit⟩ | ⟨Δ,hΔ,hV,hSub,hBd,_,⟨L⟩,hCover,_⟩
    · have hZ := separator_eq_gates (hSize.trans (by decide)) (fun i j =>
        hHit (hRim.symm ▸ mem_range_self (i,j)) (hPorts.symm ▸ mem_range_self (i,j))
          (arm i j) (arm_isPath i j))
      rw [hZ,gates_card] at hSize
      omega
    · have hSize : (R.rendition.dec.boundary Δ).ncard ≤ 3 := by
        rw [hRim,hPorts] at L
        exact linkage_card_le_three L
      have hZ := separator_eq_gates hSize (fun i j =>
        noose_meets_rim_vortex_walk hS R hΔ hSub hV hBd
          (hRim.symm ▸ mem_range_self (i,j)) (hPorts.symm ▸ mem_range_self (i,j)) (arm i j))
      have hG : gate 0 ∈ R.rendition.dec.boundary Δ := hZ.symm ▸ mem_range_self 0
      obtain ⟨D,hD,hr⟩ := mem_iUnion₂.mp (hCover hG)
      obtain ⟨hDΔ,hvD⟩ := mem_iUnion.mp hr
      obtain ⟨v,hv,hvR⟩ := hSpare D hD hvD
      have hOuter : R.point v ∈ discBd R.rendition.disk := by
        change v ∈ R.rendition.dec.boundary R.rendition.disk
        rw [← R.rendition.rim,hRim]
        exact hvR
      have hVΔ : R.point v ∈ Δ := hDΔ hv
      have hvbd : v ∈ R.rendition.dec.boundary Δ := by
        by_contra hn
        exact (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) hΔ hSub ⟨hVΔ,hn⟩).2 hOuter
      obtain ⟨k,hk⟩ := hZ ▸ hvbd
      obtain ⟨⟨a,b⟩,hab⟩ := hvR
      have h1 : v.val < 6 := by rw [← hab]; change 2*a.val+b.val < 6; omega
      have h2 : 6 ≤ v.val := by rw [← hk]; change 6 ≤ 6+k.val; omega
      omega
  · rw [nest_count_full hS hRim hPorts hSingle M,nest_count_full hS hRim hPorts hSingle N] at hLess
    exact (Nat.lt_irrefl _) hLess

end Paper2.ExtTW2022.CleanCellExample
