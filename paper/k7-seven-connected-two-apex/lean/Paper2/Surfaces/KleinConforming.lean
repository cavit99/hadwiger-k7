module

public import Paper2.Surfaces.KleinFacialDisks
public import Paper2.Surfaces.KleinFixedExclusion
public import Paper2.Surfaces.KleinSubdivisionRealisation
public import Paper2.Surfaces.KleinSurfaceTopology
public import GraphMinor.GM11.Section6

/-! Closed facial drawings for the conforming expansion of the Klein mesh. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open GraphMinor Surface Set Topology SimpleGraph

/-- The faces are indexed by the combinatorial disks, with their actual
boundary edge labels retained. -/
structure FacialDrawing (s : SurfaceKind) {V : Type} (G : SimpleGraph V) (D : Disks G) where
  drawing : SimpleDrawing s G
  face : D → Set s.Space
  isOpen : ∀ C, IsOpen (face C)
  disjoint_faces : Pairwise fun C C' => Disjoint (face C) (face C')
  off_support : ∀ C, Disjoint drawing.drawing.U (face C)
  covers : drawing.drawing.Uᶜ = ⋃ C, face C
  closed_disc : ∀ C, IsClosedDisc (closure (face C))
  disc_interior : ∀ C, closure (face C) \ discBd (closure (face C)) = face C
  boundary : ∀ C, discBd (closure (face C)) =
    ⋃ e : G.edgeSet, ⋃ (_ : e.val ∈ C.val.edgeSet), closure (drawing.edge e).val
  circuit : ∀ C ∈ D, IsCircuit C
  two_faces : ∀ e : G.edgeSet, {C ∈ D | e.val ∈ C.edgeSet}.ncard = 2

/-- Each split introduces exactly one label, so finiteness is available
throughout any conforming expansion. -/
theorem finite_of_conformingExpansion {A B : GraphWithDisks} [Finite A.Vertex]
    (h : Relation.ReflTransGen ConformingStep A B) : Finite B.Vertex := by
  induction h with
  | refl => infer_instance
  | tail _ hStep ih =>
    obtain ⟨_,_,_,rfl⟩ := hStep
    let : Finite _ := ih
    exact inferInstanceAs (Finite (Option _))

private theorem circuit_vertex_incident {V : Type} {G : SimpleGraph V} {C : G.Subgraph}
    (hC : IsCircuit C) {x : V} (hx : x ∈ C.verts) : ∃ y, C.Adj x y := by
  obtain ⟨v,p,hCycle,rfl⟩ := hC
  obtain ⟨e,he,hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hCycle.not_nil).mp
    ((p.mem_verts_toSubgraph).mp hx)
  induction e using Sym2.ind with
  | _ a b =>
    have hab := (Walk.adj_toSubgraph_iff_mem_edges (p := p)).mpr he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨b,hab⟩
    · exact ⟨a,hab.symm⟩

theorem project_endpoint {V : Type} {G : SimpleGraph V} {v : V} (S : Split G v)
    (a b : V) : (S.endpoint a b).getD v = a := by
  classical
  by_cases h : a = v ∧ b ∉ S.first
  · simp [Split.endpoint,h]
  · simp [Split.endpoint,h]

/-- The unchanged endpoint of any edge identifies its lift. Therefore
distinct circuits keep distinct facial labels after a split. -/
theorem Split.lift_injOn_circuits {V : Type} {G : SimpleGraph V} {v : V} (S : Split G v) :
    InjOn S.lift {C | IsCircuit C} := by
  intro C hC P hP hLift
  have recover {C P : G.Subgraph} (hCP : S.lift C = S.lift P) {x y : V}
      (hx : x ≠ v) (hxy : C.Adj x y) : P.Adj x y := by
    have hEdge := (S.lift_adj_at_unchanged C hx (S.endpoint y x)).mpr ⟨y,hxy,rfl⟩
    rw [hCP] at hEdge
    obtain ⟨z,hz,he⟩ := (S.lift_adj_at_unchanged P hx _).mp hEdge
    have heq : y = z := by
      simpa only [project_endpoint] using congrArg (fun w : Option V => w.getD v) he
    exact heq.symm ▸ hz
  have adj_le {C P : G.Subgraph} (hCP : S.lift C = S.lift P) {x y : V} (h : C.Adj x y) :
      P.Adj x y := by
    by_cases hx : x = v
    · subst x
      exact (recover hCP (C.adj_sub h).ne.symm h.symm).symm
    · exact recover hCP hx h
  refine Subgraph.ext (Set.ext fun x => ?_)
    (funext₂ fun _ _ => propext ⟨adj_le hLift,adj_le hLift.symm⟩)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y,hxy⟩ := circuit_vertex_incident hC h
    exact P.edge_vert (adj_le hLift hxy)
  · obtain ⟨y,hxy⟩ := circuit_vertex_incident hP h
    exact C.edge_vert (adj_le hLift.symm hxy)

/-- A locally planar subdivision of a closed facial drawing realises
the whole host on the same surface. -/
theorem FacialDrawing.realise_subdivision {s : SurfaceKind} [T2Space s.Space]
    {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Disks G} (F : FacialDrawing s G D) (M : Subdivision G H)
    (hIncident : ∀ v, ∃ w, G.Adj v w)
    (hLocal : LocallyPlanar (M.image ⊤) (M.image '' D)) : HasSurfaceEmbedding s H := by
  refine M.exists_surface_drawing_of_locallyPlanar F.drawing hIncident hLocal F.circuit
    (fun C => closure (F.face C)) F.closed_disc F.boundary ?_ ?_
  · intro C C' hne
    simpa only [F.disc_interior] using F.disjoint_faces hne
  · intro C
    simpa only [F.disc_interior] using F.off_support C

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open GraphMinor Surface Set Topology SimpleGraph HegdeThomas

/-- A boundary point of a mesh face lies in a second closed mesh face.
An open point of the first face cannot have that property. -/
theorem interior_closure_facial_eq {j : ℕ} (hj : 4 ≤ j)
    (c : Cell j) : interior (closure (face c)) = face c := by
  apply subset_antisymm _ (face_isOpenDisc c).1.subset_interior_closure
  intro x hx
  by_contra h
  have hf : x ∈ frontier (face c) :=
    ⟨interior_subset hx, by rwa [(face_isOpenDisc c).1.interior_eq]⟩
  rw [facialDisk_frontier hj c] at hf
  simp only [mem_iUnion] at hf
  obtain ⟨e,he,hxEdge⟩ := hf
  let incident : Set (kleinMesh j).Subgraph :=
    {C ∈ TriangularDisks (kleinMesh j) | e.val ∈ C.edgeSet}
  have hIncident : incident.ncard = 2 := (triangular_disks hj).2.1 _ e.property
  have hc : facialDisk c ∈ incident := ⟨facialDisk_mem hj c,he⟩
  have hOther : ∃ C ∈ incident, C ≠ facialDisk c := by
    by_contra! hOnly
    have heq : incident = {facialDisk c} :=
      Set.Subset.antisymm (fun C hC => hOnly C hC) (singleton_subset_iff.mpr hc)
    simp [heq] at hIncident
  obtain ⟨C,hC,hNe⟩ := hOther
  change C ∈ TriangularDisks (kleinMesh j) ∧ e.val ∈ C.edgeSet at hC
  rw [triangular_disks_are_facial hj] at hC
  obtain ⟨⟨d,rfl⟩,heD⟩ := hC
  have hdx : x ∈ closure (face d) := by
    apply frontier_subset_closure
    rw [facialDisk_frontier hj d]
    exact mem_iUnion₂.mpr ⟨e,heD,hxEdge⟩
  have hcd : c ≠ d := fun hEq => hNe (congrArg facialDisk hEq.symm)
  have hDisjoint : Disjoint (closure (face c)) (face d) :=
    (faces_disjoint hcd).closure_left (face_isOpenDisc d).1
  have hInner := (hDisjoint.mono_left interior_subset).closure_right isOpen_interior
  exact Set.disjoint_left.mp hInner hx hdx

/-- The original Klein mesh is a closed facial drawing of its abstract
triangular disk system. -/
noncomputable def facialDrawing {j : ℕ} (hj : 4 ≤ j) :
    FacialDrawing .klein (kleinMesh j) (TriangularDisks (kleinMesh j)) := by
  let cell (C : TriangularDisks (kleinMesh j)) : Cell j :=
    Classical.choose (show C.val ∈ range facialDisk by
      rw [← triangular_disks_are_facial hj]
      exact C.property)
  have hCell (C : TriangularDisks (kleinMesh j)) : facialDisk (cell C) = C.val :=
    Classical.choose_spec (show C.val ∈ range facialDisk by
      rw [← triangular_disks_are_facial hj]
      exact C.property)
  have hSurj : Function.Surjective cell := by
    intro c
    exact ⟨⟨facialDisk c,facialDisk_mem hj c⟩,
      facialDisk_injective hj (hCell ⟨facialDisk c,facialDisk_mem hj c⟩)⟩
  have hOff (c : Cell j) : Disjoint (drawing hj).drawing.U (face c) := by
    refine Set.disjoint_left.mpr fun x hx hFace => ?_
    apply (show x ∈ (drawing hj).drawing.Uᶜ by
      rw [faces_cover hj]
      exact mem_iUnion.mpr ⟨c,hFace⟩) hx
  have hBd (c : Cell j) : discBd (closure (face c)) = frontier (face c) := by
    rw [← GM11.IsClosedDisc.frontier_eq_discBd klein_isClosedSurface (closedDisc_closure_face hj c)]
    simp only [frontier, closure_closure, interior_closure_facial_eq hj,
      (face_isOpenDisc c).1.interior_eq]
  refine {
    drawing := drawing hj
    face := fun C => face (cell C)
    isOpen := fun C => (face_isOpenDisc (cell C)).1
    disjoint_faces := fun C C' h => faces_disjoint
      (fun he => h (Subtype.ext ((hCell C).symm.trans ((congrArg facialDisk he).trans (hCell C')))))
    off_support := fun C => hOff (cell C)
    covers := ?_
    closed_disc := fun C => closedDisc_closure_face hj (cell C)
    disc_interior := ?_
    boundary := ?_
    circuit := (triangular_disks hj).1
    two_faces := fun e => (triangular_disks hj).2.1 _ e.property }
  · rw [faces_cover hj]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨C,rfl⟩ := hSurj c
      exact ⟨C,hc⟩
    · rintro ⟨C,hC⟩
      exact ⟨cell C,hC⟩
  · intro C
    rw [hBd, frontier, (face_isOpenDisc (cell C)).1.interior_eq]
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.not_not.mp (fun hx => h.2 ⟨h.1,hx⟩),
      fun h => ⟨subset_closure h, fun he => he.2 h⟩⟩
  · intro C
    rw [hBd, facialDisk_frontier hj, hCell]

private theorem mesh_incident {j : ℕ} (hj : 4 ≤ j) (v : Vertex j) :
    ∃ w, (kleinMesh j).Adj v w := by
  change ((kleinMesh j).neighborSet v).Nonempty
  apply nonempty_of_ncard_ne_zero
  have hD : 4 ≤ ((kleinMesh j).neighborSet v).ncard :=
    minDegree_of_connected (kleinMesh_fourConnected hj) v
  omega

/-- Local planarity on a subdivision of the original triangulation
already gives an embedding of the host on the Klein bottle. -/
theorem klein_embedding_of_locallyPlanar_subdivision {j : ℕ} (hj : 4 ≤ j)
    {W : Type} [Finite W] {H : SimpleGraph W} (M : Subdivision (kleinMesh j) H)
    (hLocal : LocallyPlanar (M.image ⊤) (M.image '' TriangularDisks (kleinMesh j))) :
    HasSurfaceEmbedding .klein H :=
  (facialDrawing hj).realise_subdivision M (mesh_incident hj) hLocal

/-- Once a single conforming split preserves a closed facial drawing,
all later operations in the fixed-mesh exclusion preserve Klein
embeddability, including the subdivision and every bridge patch. -/
theorem fixed_klein_exclusion_of_conforming_split (ext : SurfaceExternalInputs)
    (realise : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {D : Disks G} {v : V}
      (S : Split G v), S.Conforming D → FacialDrawing .klein G D →
        Nonempty (FacialDrawing .klein S.graph (S.disks D))) :
    KleinTriangulationExclusion := by
  apply fixed_klein_exclusion_of_local_realisation ext
  intro W _ H hLocal
  obtain ⟨A,hA,M,hM⟩ := hLocal
  have hIncident : ∀ v, ∃ w, A.graph.Adj v w :=
    hasNeighbour_of_conformingExpansion hA (mesh_incident (by decide : 4 ≤ 4))
  let : Finite A.Vertex := finite_of_conformingExpansion hA
  have hDrawing : Nonempty (FacialDrawing .klein A.graph A.disks) := by
    clear hM M hIncident
    induction hA with
    | refl => exact ⟨facialDrawing (by decide : 4 ≤ 4)⟩
    | @tail B _ hB hStep ih =>
      let : Finite B.Vertex := finite_of_conformingExpansion hB
      obtain ⟨v,S,hS,rfl⟩ := hStep
      obtain ⟨F⟩ := ih
      exact realise S hS F
  obtain ⟨F⟩ := hDrawing
  exact F.realise_subdivision M hIncident hM

end Paper2.Surfaces.KleinSquareMesh
