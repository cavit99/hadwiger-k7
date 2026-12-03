module

public import Paper2.Surfaces.TWCrop
import GraphMinor.GM07.NetSwapBoundary
import GraphMinor.GM11.RadialChord
import GraphMinor.Surface.SurfaceGraph
import Mathlib.Data.DFinsupp.WellFounded

/-! Lift trace discs from crops and apply the tight-nest descent. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph
open GraphMinor.GM09

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}

/-- A nest in the graph cropped along the proposed surgery boundary.
The crop equality fixes the edge ownership and all node labels. -/
structure TWCroppedNest (hS : IsClosedSurface S) (D : TWDecomposition S G) (n : ℕ) where
  disk : Set S
  closed : IsClosedDisc disk
  noose : ∀ Δ ∈ D.cells, Disjoint (discInt Δ) (discBd disk)
  order : CyclicPerm (D.cropGraph disk).verts
  cylindrical : TWCylindricalRendition (S := S) (D.cropGraph disk).coe order
  decomposition : cylindrical.rendition.dec = D.crop hS closed noose
  outer : cylindrical.rendition.disk = disk
  nest : cylindrical.Nest n
  rim : nest.IsRendition

/-- A crop retains only a subset of the original cells. -/
theorem TWCroppedNest.finite_cells {hS : IsClosedSurface S}
    {D : TWDecomposition S G} {n : ℕ} (L : TWCroppedNest hS D n) (hD : D.cells.Finite) :
    L.cylindrical.rendition.dec.cells.Finite := by
  rw [L.decomposition]
  exact hD.subset (fun _ h => h.1)

/-- The local and ambient closed node counts agree throughout a crop. -/
theorem TWCroppedNest.nodeCount_of_crop {hS : IsClosedSurface S}
    {D : TWDecomposition S G} {n : ℕ} (C : TWCroppedNest hS D n)
    (N : C.cylindrical.Nest n) (i : Fin n) :
    N.nodeCount i = (D.nodes ∩ D.discVertices (N.disk i)).ncard := by
  unfold TWCylindricalRendition.Nest.nodeCount
  rw [C.decomposition]
  exact D.crop_node_count hS C.closed C.noose
    (Eq.mp (congrArg (fun disk => N.disk i ⊆ disk) C.outer) (N.disk_le i))

/-- The closed side paired with a trace arc on a strip contains both
ends of the arc. -/
theorem ends_mem_closed_trace_side {T A J : Set S} {u v : S}
    (hT : IsClosedDisc T) (hA : IsLineWithEnds A u v) (hJ : IsClosed J)
    (hb : discBd T = J ∪ A) : ({u,v} : Set S) ⊆ J := by
  obtain ⟨a,ha,haR,ha0,ha1⟩ := hA.exists_arc
  obtain ⟨b,hbArc,hb0,hb1,hCover,hTouch⟩ :=
    GM07.exists_complementary_disc_boundary_arc hT a ha (haR.symm ▸ hb ▸ subset_union_right)
  have hB : IsLineWithEnds (range b) u v :=
    (hb0.trans ha0) ▸ (hb1.trans ha1) ▸ hbArc.isLineWithEnds
  have hBSub : range b \ {u,v} ⊆ J := by
    rintro p ⟨⟨t,rfl⟩,hn⟩
    have hp : b t ∈ J ∪ A := by
      rw [← hb,← hCover]
      exact Or.inr (mem_range_self t)
    refine hp.resolve_right ?_
    intro hpA
    obtain ⟨q,hq⟩ := haR.symm ▸ hpA
    rcases hTouch q t hq with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hn (Or.inl (hb0.trans ha0))
    · exact hn (Or.inr (hb1.trans ha1))
  have hBJ : range b ⊆ J :=
    GM11.closure_sdiff_pair hB ▸ closure_minimal hBSub hJ
  rintro p (rfl | rfl)
  · exact hBJ hB.left_mem
  · exact hBJ hB.right_mem

variable {hS : IsClosedSurface S} {Ω : CyclicPerm V} {n : ℕ}
    (R : TWCylindricalRendition (S := S) G Ω) (L : TWCroppedNest hS R.rendition.dec n)

/-- A grounded cycle lifts with its chosen trace when the retained
cells use their original tie-breakers. The only points where deleted
cells can affect a trace strip are its ends. -/
def TWCroppedNest.liftGroundedCycle (N : L.cylindrical.GroundedCycle)
    (hDisk : L.disk ⊆ R.rendition.disk)
    (hTie : ∀ Δ ∈ R.rendition.dec.cells, Δ ⊆ L.disk →
      L.cylindrical.tieBreaker Δ = R.tieBreaker Δ)
    (hOutside : ∀ Δ ∈ R.rendition.dec.cells, ¬ Δ ⊆ L.disk →
      Δ ∩ L.disk ⊆ range R.point) : R.GroundedCycle := by
  let D := R.rendition.dec
  let H := D.cropGraph L.disk
  have hHom (x : H.verts) : H.hom x = x.val := rfl
  have hPoint (x : H.verts) : L.cylindrical.point x = R.point x.val := by
    unfold TWCylindricalRendition.point
    rw [L.decomposition]
    rfl
  have hLocalRange {p : S} (hp : p ∈ L.disk) (hv : p ∈ range R.point) :
      p ∈ range L.cylindrical.point := by
    obtain ⟨x,rfl⟩ := hv
    exact ⟨(⟨x,hp⟩ : H.verts),hPoint _⟩
  have hCells (i : Fin N.blocks) : N.cell i ∈ D.cells ∧ N.cell i ⊆ L.disk := by
    have h := N.cell_mem i
    rw [L.decomposition] at h
    exact h
  have hBoundary (Δ : Set S) : L.cylindrical.rendition.dec.boundary Δ =
      Subtype.val ⁻¹' D.boundary Δ := by
    ext x
    change L.cylindrical.point x ∈ discBd Δ ↔ R.point x.val ∈ discBd Δ
    rw [hPoint]
  have hBoundaryRange {Δ : Set S} (hΔ : Δ ⊆ L.disk) :
      L.cylindrical.point '' L.cylindrical.rendition.dec.boundary Δ =
        R.point '' D.boundary Δ := by
    rw [hBoundary]
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,(hPoint x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let y : H.verts := ⟨x,hΔ (discBd_subset Δ hx)⟩
      exact ⟨y,hx,hPoint y⟩
  have hCard {Δ : Set S} (hΔ : Δ ⊆ L.disk) :
      (L.cylindrical.rendition.dec.boundary Δ).ncard = (D.boundary Δ).ncard := by
    rw [hBoundary]
    apply ncard_preimage_of_injective_subset_range Subtype.val_injective
    intro x hx
    exact ⟨(⟨x,hΔ (discBd_subset Δ hx)⟩ : H.verts),rfl⟩
  have hKeptCell {Δ : Set S} (hΔ : Δ ∈ D.cells) (hIn : Δ ⊆ L.disk) :
      Δ ∈ L.cylindrical.rendition.dec.cells := by
    rw [L.decomposition]
    exact ⟨hΔ,hIn⟩
  let ends (i : Fin N.blocks) : Set S :=
    {L.cylindrical.point (N.junction i), L.cylindrical.point (N.junction (N.next i))}
  have hEnds (i : Fin N.blocks) : ends i =
      {R.point (H.hom (N.junction i)),R.point (H.hom (N.junction (N.next i)))} := by
    simp only [ends,hPoint,hHom]
  have hStripEnds (i : Fin N.blocks) {T : Set S} (hT : IsClosedDisc T)
      (hTb : discBd T = closure (N.side i) ∪ N.arc i) : ends i ⊆ closure (N.side i) :=
    ends_mem_closed_trace_side hT (N.arc_ends i) isClosed_closure hTb
  refine {
    blocks := N.blocks
    uses_multiple_cells := N.uses_multiple_cells
    junction := fun i => H.hom (N.junction i)
    next := N.next
    next_eq := N.next_eq
    path := fun i => (N.path i).map H.hom
    cell := N.cell
    cell_mem := fun i => (hCells i).1
    cell_small := ?small
    junction_nodes := ?nodes
    path_nonempty := fun i => by simpa only [Walk.length_map] using N.path_nonempty i
    path_in_cell := ?path
    consecutive_cells := N.consecutive_cells
    start := H.hom N.start
    cycle := N.cycle.map H.hom
    isCycle := N.isCycle.map Subtype.val_injective
    cycle_blocks := ?blocks
    side := N.side
    side_component := fun i => by simpa only [hPoint,hHom] using N.side_component i
    side_two := ?two
    side_three := ?three
    arc := N.arc
    arc_ends := fun i => by simpa only [hPoint,hHom] using N.arc_ends i
    arc_off_cells := ?arc
    shift := ?strip
    arc_intersections := by simpa only [hPoint,hHom] using N.arc_intersections }
  case small =>
    intro i h
    apply N.cell_small i
    change 4 ≤ (L.cylindrical.rendition.dec.boundary (N.cell i)).ncard
    rw [hCard (hCells i).2]
    exact h
  case nodes =>
    intro i
    have h := N.junction_nodes i
    rw [L.decomposition,D.crop_nodes] at h
    change (N.junction i).val ∈ R.rendition.dec.nodes at h
    rwa [hHom]
  case path =>
    intro i e he
    rw [Walk.edges_map] at he
    obtain ⟨f,hf,hfe⟩ := List.mem_map.mp he
    let f' : H.coe.edgeSet := ⟨f,(N.path i).edges_subset_edgeSet hf⟩
    have h' := N.path_in_cell i f' hf
    rw [L.decomposition] at h'
    change D.drawing.line (D.cropEdge L.disk f') ⊆ N.cell i at h'
    have he' : D.cropEdge L.disk f' = e := Subtype.ext hfe
    exact he' ▸ h'
  case blocks =>
    simp only [Walk.darts_map,N.cycle_blocks,List.map_flatten,List.map_ofFn,Function.comp_def]
  case two =>
    intro i h
    rw [← hTie _ (hCells i).1 (hCells i).2]
    exact N.side_two i ((hCard (hCells i).2).trans h)
  case three =>
    intro i h
    rw [← hBoundaryRange (hCells i).2]
    exact N.side_three i ((hCard (hCells i).2).trans h)
  case arc =>
    intro i Δ hΔ
    rw [← hEnds i]
    by_cases hIn : Δ ⊆ L.disk
    · exact N.arc_off_cells i Δ (hKeptCell hΔ hIn)
    · obtain ⟨T,hT,hTsub,hTb,_,hV⟩ := N.shift i
      intro p hp
      have hpTb : p ∈ discBd T := by rw [hTb]; exact Or.inr hp.1
      have hpT : p ∈ T := discBd_subset T hpTb
      have hpL : p ∈ L.disk :=
        (Eq.mp (congrArg (fun disk => T ⊆ disk) L.outer) hTsub) hpT
      exact hV ⟨hpT,hLocalRange hpL (hOutside Δ hΔ hIn ⟨hp.2,hpL⟩)⟩
  case strip =>
    intro i
    obtain ⟨T,hT,hTsub,hTb,hTC,hV⟩ := N.shift i
    have hTL : T ⊆ L.disk := Eq.mp (congrArg (fun disk => T ⊆ disk) L.outer) hTsub
    refine ⟨T,hT,hTL.trans hDisk,hTb,?_,?_⟩
    · intro Δ hΔ
      by_cases hIn : Δ ⊆ L.disk
      · exact hTC Δ (hKeptCell hΔ hIn)
      · intro p hp
        exact hStripEnds i hT hTb (hV ⟨hp.1,
          hLocalRange (hTL hp.1) (hOutside Δ hΔ hIn ⟨hp.2,hTL hp.1⟩)⟩)
    · rw [← hEnds i]
      exact fun _ hp => hV ⟨hp.1,hLocalRange (hTL hp.1) hp.2⟩

private theorem outside_cells_meet_grounded_crop_at_vertices (E : R.GroundedCycle)
    (hTrace : discBd L.disk = E.trace) :
    ∀ Δ ∈ R.rendition.dec.cells, ¬ Δ ⊆ L.disk → Δ ∩ L.disk ⊆ range R.point := by
  intro Δ hΔ hOut p hp
  let D := R.rendition.dec
  have hNo := (D.cell_in_crop_or_int_disjoint hS L.closed hΔ (L.noose Δ hΔ)).resolve_left hOut
  have hBd : p ∈ discBd L.disk := by
    by_contra hn
    have hCl := (D.closedDisc Δ hΔ).subset_closure_discInt hp.1
    have hOpen := L.closed.isOpen_discInt (fun q => (hS.2.2 q).isManifoldPoint)
    obtain ⟨q,hq₁,hq₂⟩ := mem_closure_iff.mp hCl (discInt L.disk) hOpen ⟨hp.2,hn⟩
    exact Set.disjoint_left.mp hNo hq₂ hq₁.1
  have ht : p ∈ E.trace := hTrace ▸ hBd
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  rcases E.arc_off_cells i Δ hΔ ⟨hi,hp.1⟩ with h | h
  · exact ⟨E.junction i,h.symm⟩
  · exact ⟨E.junction (E.next i),h.symm⟩

/-- Return every cropped nest to the fixed ambient rendition. The
trace discs stay fixed and the cycles retain their original labels. -/
theorem TWCroppedNest.exists_nest_lift (N : L.cylindrical.Nest n)
    (hDisk : L.disk ⊆ R.rendition.disk)
    (hVortex : L.cylindrical.vortex = R.vortex)
    (hTie : ∀ Δ ∈ R.rendition.dec.cells, Δ ⊆ L.disk →
      L.cylindrical.tieBreaker Δ = R.tieBreaker Δ)
    (E : R.GroundedCycle) (hTrace : discBd L.disk = E.trace) :
    ∃ M : R.Nest n, ∀ i, M.disk i = N.disk i ∧
      (M.cycle i).vertices = Subtype.val '' (N.cycle i).vertices := by
  have hOutside := outside_cells_meet_grounded_crop_at_vertices R L E hTrace
  let cycle (i : Fin n) := L.liftGroundedCycle R (N.cycle i) hDisk hTie hOutside
  have hVertices (i : Fin n) : (cycle i).vertices = Subtype.val '' (N.cycle i).vertices := by
    ext x
    change x ∈ ((N.cycle i).cycle.map (R.rendition.dec.cropGraph L.disk).hom).support ↔ _
    rw [Walk.support_map]
    exact List.mem_map
  have hLe (i : Fin n) : N.disk i ⊆ R.rendition.disk :=
    (Eq.mp (congrArg (fun disk => N.disk i ⊆ disk) L.outer) (N.disk_le i)).trans hDisk
  refine ⟨{ cycle := cycle, disk := N.disk, disk_closed := N.disk_closed
            disk_le := hLe
            surrounds := fun i => Eq.mp (congrArg (fun vortex => vortex ⊆ N.disk i) hVortex)
              (N.surrounds i)
            trace := N.trace, disjoint := ?_, nested := N.nested },fun i => ⟨rfl,hVertices i⟩⟩
  intro i j hij
  rw [hVertices,hVertices,disjoint_image_iff Subtype.val_injective]
  exact N.disjoint hij

/-- Apply TW Lemma 28 after choosing an ambient nest of least closed
node count. The prepared crop retains the node positions and uses the
ambient tie-breakers. The ambient family is closed under replacing
the nest in any prepared rendition. This permits moving rim edge
cells to the inside before cropping. -/
theorem exists_tight_crop_of_trace_lift [Finite V] (hS : IsClosedSurface S)
    (h28 : TWLemma28) {Ω : CyclicPerm V} {n θ : ℕ}
    (hθ : 2 ≤ θ) (hn : 0 < n) (hSize : n ≤ θ / 2)
    (P : Set ((R : TWCylindricalRendition (S := S) G Ω) × R.Nest n)) (hP : P.Nonempty)
    (hPrepare : ∀ C ∈ P, ∃ (A : TWCylindricalRendition (S := S) G Ω)
        (E : A.GroundedCycle) (L : TWCroppedNest hS A.rendition.dec n),
      A.rendition.dec.nodes = C.1.rendition.dec.nodes ∧
      A.rendition.dec.drawing.point = C.1.rendition.dec.drawing.point ∧
      (∀ i, L.nest.disk i = C.2.disk i) ∧
      A.rendition.dec.cells.Finite ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ ∧
      L.disk ⊆ A.rendition.disk ∧ L.cylindrical.vortex = A.vortex ∧
      (∀ Δ ∈ A.rendition.dec.cells, Δ ⊆ L.disk → L.cylindrical.tieBreaker Δ = A.tieBreaker Δ) ∧
      discBd L.disk = E.trace ∧ ∀ M : A.Nest n, ⟨A,M⟩ ∈ P) :
    ∃ C ∈ P, ∃ (A : TWCylindricalRendition (S := S) G Ω) (L : TWCroppedNest hS A.rendition.dec n),
      A.rendition.dec.nodes = C.1.rendition.dec.nodes ∧
      A.rendition.dec.drawing.point = C.1.rendition.dec.drawing.point ∧
      (∀ i, L.nest.disk i = C.2.disk i) ∧
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ ∧
      L.cylindrical.IsTight θ := by
  let count : ((R : TWCylindricalRendition (S := S) G Ω) × R.Nest n) → Lex (Fin n → ℕ) :=
    fun C => toLex C.2.nodeCount
  obtain ⟨C,hC,hMin⟩ := (InvImage.wf count wellFounded_lt).has_min P hP
  obtain ⟨A,E,L,hNodes,hPoints,hDisk,hFinite,hDepth,hSub,hVortex,hTie,hTrace,hNest⟩ := hPrepare C hC
  have hSame (i : Fin n) : L.nest.nodeCount i = C.2.nodeCount i := by
    rw [L.nodeCount_of_crop,hNodes,hDisk]
    unfold TWCylindricalRendition.Nest.nodeCount TWDecomposition.discVertices
    rw [hPoints]
  refine ⟨C,hC,A,L,hNodes,hPoints,hDisk,hDepth,?_⟩
  rcases h28 L.cylindrical L.nest (L.finite_cells hFinite) hθ hn hSize L.rim hDepth with hTight | ⟨N,hLess⟩
  · exact hTight
  · obtain ⟨M,hDisk'⟩ := L.exists_nest_lift A N hSub hVortex hTie E hTrace
    have hSame' (i : Fin n) : N.nodeCount i = M.nodeCount i := by
      rw [L.nodeCount_of_crop,← (hDisk' i).1]
      rfl
    obtain ⟨i,hi,heq⟩ := hLess
    have hi' : M.nodeCount i < C.2.nodeCount i := by
      rwa [← hSame' i,← hSame i]
    exact (hMin ⟨A,M⟩ (hNest M) ⟨i,fun j hj => (hSame' j).symm.trans ((heq j hj).trans (hSame j)),
      hi'⟩).elim

end Paper2.Surfaces
