module

public import Paper2.ExtHT2018.ExpandedDoubleCover
public import Paper2.ExtHT2018.SubdividedCircuits
public import Paper2.ExtHT2018.PatchSociety
public import Paper2.ExtHT2018.CrossCycle

/-! The planar-patch alternative for arbitrary conforming expansions,
once attachments are assigned to the lifted faces. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

variable {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}

private theorem expanded_face_outside [Finite V]
    (P : ExpansionProjection (kleinMesh 4) A.graph) (M : Subdivision A.graph G)
    {C : (kleinMesh 4).Subgraph} (hC : C ∈ TriangularDisks (kleinMesh 4))
    {C' : A.graph.Subgraph} (hTrack : P.Tracks C C') :
    1 < ((M.image ⊤).verts \ (M.image C').verts).ncard := by
  have hn : 1 < C.vertsᶜ.ncard := by
    rw [ncard_compl,hC.2.1]
    change 1 < Nat.card (Fin 4 × Fin 8) - 3
    simp
  obtain ⟨a,ha,b,hb,hab⟩ := (Set.one_lt_ncard (s := C.vertsᶜ)).mp hn
  obtain ⟨⟨y,hy⟩⟩ := (P.connected a).nonempty
  obtain ⟨⟨z,hz⟩⟩ := (P.connected b).nonempty
  have outside {w : A.Vertex} {c : Vertex 4} (hw : P.project w = c) (h : c ∉ C.verts) :
      M.branch w ∈ (M.image ⊤).verts \ (M.image C').verts := by
    exact ⟨(M.branch_mem_image_iff _ _).mpr trivial,
      fun hw' => h (hw ▸ hTrack.mem_project ((M.branch_mem_image_iff _ _).mp hw'))⟩
  exact (Set.one_lt_ncard (s := (M.image ⊤).verts \ (M.image C').verts)).mpr
    ⟨M.branch y,outside hy ha,M.branch z,outside hz hb,
    fun he => hab (hy.symm.trans ((congrArg P.project (M.branch.injective he)).trans hz))⟩

private theorem expanded_face_boundaries [Finite V]
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A) (M : Subdivision A.graph G) :
    ∀ C ∈ M.image '' A.disks, IsCircuit C ∧ 1 < ((M.image ⊤).verts \ C.verts).ncard := by
  obtain ⟨hfinite,hCircuits⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  obtain ⟨P,face,_,hsurj,hTrack,_⟩ := exists_expansionProjection_disks hexp
    (fun C hC _ => ((triangular_disks (j := 4) le_rfl).1 C hC).incident)
  rintro _ ⟨C,hC,rfl⟩
  obtain ⟨D,he⟩ := hsurj ⟨C,hC⟩
  have hD : (face D).val = C := congrArg Subtype.val he
  exact ⟨M.image_isCircuit (hCircuits C hC),expanded_face_outside P M D.property (hD ▸ hTrack D)⟩

/-- Given a face assignment for all bridge attachments in any conforming
expansion, a weakly four-connected host either has a locally planar
extension of the fixed mesh or has a cross in one of the assigned patches. -/
theorem fixed_mesh_locallyPlanar_or_expansion_patch_cross [Finite V]
    (hG : WeaklyFourConnected G)
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A) (M : Subdivision A.graph G)
    (assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ M.image '' A.disks ∧
      B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨
      ∃ C ∈ M.image '' A.disks, ∃ T : List V,
        {x | x ∈ T} = C.verts ∧
        (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1,e.2) = s(u,v)) ∧
        HP25.IsCycleList (bridgePatch assign C).spanningCoe T ∧
        HP25.IsCrossed (bridgePatch assign C).spanningCoe T := by
  exact (locallyPlanar_or_assigned_cross_of_weaklyFourConnected hG assign hAssign
    (expanded_face_boundaries hexp M)).imp
    (fun h => ⟨A,hexp,M,h⟩) id

/-- Read a crossed assigned patch on a walk around its lifted disk. -/
theorem fixed_mesh_locallyPlanar_or_expansion_patch_walk [Finite V]
    (hG : WeaklyFourConnected G)
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A) (M : Subdivision A.graph G)
    (assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ M.image '' A.disks ∧
      B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨
      ∃ C ∈ A.disks, ∃ (r : V) (R : G.Walk r r), R.IsCycle ∧ R.toSubgraph = M.image C ∧
        HP25.IsCrossed (bridgePatch assign (M.image C)).spanningCoe R.support.dropLast := by
  classical
  have hBoundary := expanded_face_boundaries hexp M
  let rim (C : M.image '' A.disks) : Σ r : V, {p : G.Walk r r // p.IsCycle ∧ p.toSubgraph = C.val} :=
    let h := (hBoundary C.val C.property).1
    ⟨h.choose,⟨h.choose_spec.choose,h.choose_spec.choose_spec⟩⟩
  rcases locallyPlanar_or_assigned_cross_on_chosen_cycles hG assign hAssign rim
    (fun C hC => (hBoundary C hC).2) with ha | ⟨C,hC⟩
  · exact Or.inl ⟨A,hexp,M,ha⟩
  · obtain ⟨D,hD,he⟩ := C.property
    exact Or.inr ⟨D,hD,(rim C).1,(rim C).2.val,(rim C).2.property.1,
      (rim C).2.property.2.trans he.symm,he.symm ▸ hC⟩

end Paper2.Surfaces.KleinSquareMesh
