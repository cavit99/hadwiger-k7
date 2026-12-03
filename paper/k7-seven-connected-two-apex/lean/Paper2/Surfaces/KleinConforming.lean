module

public import Paper2.Surfaces.KleinFacialDisks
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
  closed_disc : ∀ C, IsClosedDisc (closure (face C))
  disc_interior : ∀ C, closure (face C) \ discBd (closure (face C)) = face C
  boundary : ∀ C, discBd (closure (face C)) =
    ⋃ e : G.edgeSet, ⋃ (_ : e.val ∈ C.val.edgeSet), closure (drawing.edge e).val
  circuit : ∀ C ∈ D, IsCircuit C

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

private theorem project_endpoint {V : Type} {G : SimpleGraph V} {v : V} (S : Split G v)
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
    closed_disc := fun C => closedDisc_closure_face hj (cell C)
    disc_interior := ?_
    boundary := ?_
    circuit := (triangular_disks hj).1 }
  · intro C
    rw [hBd, frontier, (face_isOpenDisc (cell C)).1.interior_eq]
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.not_not.mp (fun hx => h.2 ⟨h.1,hx⟩),
      fun h => ⟨subset_closure h, fun he => he.2 h⟩⟩
  · intro C
    rw [hBd, facialDisk_frontier hj, hCell]

end Paper2.Surfaces.KleinSquareMesh
