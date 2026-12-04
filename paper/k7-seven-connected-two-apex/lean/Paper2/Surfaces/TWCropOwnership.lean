module

public import Paper2.Surfaces.TWCrop
public import GraphMinor.GM07.MatchDiscs
public import GraphMinor.GM14.WhitneyFaces

/-! The crop discs determine the partition of the host edges. An open
edge is in a single cell and never lies on a crop trace. -/

@[expose] public section

namespace Paper2.Surfaces.TWDecomposition

open GraphMinor SimpleGraph Surface Set

variable {S V I : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  (D : TWDecomposition S G) (disk : I → Set S)

/-- The vertices and full edge arcs remaining outside the open crops.
For example, this owns a chord drawn outside a crop with both ends on
its rim. -/
def cropExterior : G.Subgraph :=
  D.cellSubgraph ((⋃ i, discInt (disk i))ᶜ)

/-- Disjoint crops partition the original graph by the positions of its
open edge arcs. Boundary vertices are shared with the exterior. -/
def edgePartition_of_crops (hS : IsClosedSurface S)
    (hDisk : ∀ i, IsClosedDisc (disk i)) (hDis : Pairwise fun i j => Disjoint (disk i) (disk j))
    (hNoose : ∀ i C, C ∈ D.cells → Disjoint (discInt C) (discBd (disk i)))
    (cuts : I → LocalVortexCut G)
    (hInside : ∀ i, (cuts i).inside = D.cropGraph (disk i))
    (hRim : ∀ i, (cuts i).rim = D.boundary (disk i)) : VortexEdgePartition G I := by
  have hClosed : IsClosed ((⋃ i, discInt (disk i))ᶜ) :=
    (isOpen_iUnion (fun i => (hDisk i).isOpen_discInt
      (fun x => (hS.2.2 x).isManifoldPoint))).isClosed_compl
  have hOpenEdge (e : G.edgeSet) {x y : V} (he : e.val = s(x,y)) :
      D.drawing.line e \ range D.drawing.point = D.drawing.line e \ {D.drawing.point x,D.drawing.point y} := by
    ext p
    refine ⟨fun hp => ⟨hp.1,?_⟩,fun hp => ⟨hp.1,?_⟩⟩
    · rintro (rfl | rfl) <;> exact hp.2 (mem_range_self _)
    · rintro ⟨v,rfl⟩
      have hv := (D.drawing.line_vertices e v).mp hp.1
      rw [he,Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hp.2 (Or.inl rfl)
      · exact hp.2 (Or.inr rfl)
  refine {
    exterior := D.cropExterior disk
    cuts := cuts
    shared := ?_
    disjoint := ?_
    edges := ?_
    exclusive := ?_ }
  · intro i x hx
    rw [hRim i]
    have hxI : D.drawing.point x ∈ disk i :=
      show x ∈ (D.cropGraph (disk i)).verts from hInside i ▸ hx.1
    have hxE : D.drawing.point x ∉ ⋃ j, discInt (disk j) := hx.2
    by_contra h
    exact hxE (mem_iUnion.mpr ⟨i,hxI,h⟩)
  · intro i j hij
    rw [hInside i,hInside j]
    exact Set.disjoint_left.mpr fun x hi hj => Set.disjoint_left.mp (hDis hij)
      (show D.drawing.point x ∈ disk i from hi) (show D.drawing.point x ∈ disk j from hj)
  · intro x y hxy
    let e : G.edgeSet := ⟨s(x,y),hxy⟩
    obtain ⟨C,hC,hLine⟩ := D.edges_in_cells e
    by_cases h : ∃ i, C ⊆ disk i
    · obtain ⟨i,hi⟩ := h
      right
      refine ⟨i,?_⟩
      rw [hInside i]
      refine ⟨e,?_,rfl⟩
      apply GM07.line_subset_of_inner (D.drawing.ends e rfl) (hDisk i).isClosed
      rw [← hOpenEdge e rfl]
      exact hLine.trans ((discInt_subset C).trans hi)
    · left
      refine ⟨e,?_,rfl⟩
      apply GM07.line_subset_of_inner (D.drawing.ends e rfl) hClosed
      rw [← hOpenEdge e rfl]
      intro p hp hIn
      obtain ⟨i,hi⟩ := mem_iUnion.mp hIn
      exact Set.disjoint_left.mp ((D.cell_in_crop_or_int_disjoint hS (hDisk i) hC
        (hNoose i C hC)).resolve_left (fun hi' => h ⟨i,hi'⟩)) (hLine hp) (discInt_subset _ hi)
  · intro i x y hIn hOut
    rw [hInside i] at hIn
    obtain ⟨e,he,hex⟩ := hIn
    obtain ⟨f,hf,hfx⟩ := hOut
    have hef : e = f := Subtype.ext (hex.trans hfx.symm)
    subst f
    obtain ⟨C,hC,hLine⟩ := D.edges_in_cells e
    obtain ⟨p,hp⟩ := GM14.Whitney.line_interior_nonempty (D.drawing.ends e hex)
    have hOpen : p ∈ D.drawing.line e \ range D.drawing.point := (hOpenEdge e hex).symm ▸ hp
    have hpBd : p ∉ discBd (disk i) :=
      Set.disjoint_left.mp (hNoose i C hC) (hLine hOpen)
    exact (hf hp.1) (mem_iUnion.mpr ⟨i,he hp.1,hpBd⟩)

end Paper2.Surfaces.TWDecomposition
