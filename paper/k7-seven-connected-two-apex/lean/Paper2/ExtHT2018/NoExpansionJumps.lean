module

public import Paper2.ExtHT2018.BranchCrossDescent
public import Paper2.ExtHT2018.BridgeTriads
public import Paper2.ExtHT2018.FixedMeshReduction

/-! In a weakly four-connected host without a complete minor of order
seven, every subdivision of a conforming expansion admits a whole
bridge assignment. This also applies after rerouting. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- The cubic twin reduction and branch-cross descent exclude all weak
T-edge minors of conforming expansions. -/
theorem fixed_mesh_K7_of_weak_tEdge (hG : WeaklyFourConnected G) {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {a b u : A.Vertex} (hab : A.graph.Adj a b) (hua : u ≠ a) (hub : u ≠ b)
    (hno : ∀ C ∈ A.disks, C.Adj a b → u ∉ C.verts)
    (hm : IsMinor (addEdge (subdivideEdge A.graph a b) none (some u)) G) : HasK7Minor G := by
  by_contra hfree
  obtain ⟨B,hB,v,hv,hmB⟩ := fixed_mesh_tEdge_descent hexp hfree hab hua hub hno hm
  obtain ⟨C,hC,_,hc⟩ := fixed_mesh_branch_cross_of_twin hB hG hfree hv hmB
  exact hfree (fixed_mesh_K7_of_branch_cross hC hG hc)

/-- Every bridge attaches wholly to one lifted disk, for any choice
of subdivision of the conforming expansion. -/
theorem fixed_mesh_expansion_bridge_assignment (hG : WeaklyFourConnected G)
    (hfree : ¬ HasK7Minor G) {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A) (M : Subdivision A.graph G) :
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      ∀ B, assign B ∈ M.image '' A.disks ∧ B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts := by
  classical
  have pair (B : G.Subgraph) (hB : IsBridge (M.image ⊤) B)
      (x : V) (hx : x ∈ B.verts ∩ (M.image ⊤).verts)
      (y : V) (hy : y ∈ B.verts ∩ (M.image ⊤).verts) (hxy : x ≠ y) :
      Confluent (M.image '' A.disks) x y := by
    by_contra hno
    obtain ⟨p,hp,hclean⟩ := hB.exists_attachment_path hx hy hxy
    rcases fixed_mesh_expansion_jump_or_tEdge hexp M hx.2 hy.2 hxy p hp hclean hno with h | h
    · exact hfree h
    · obtain ⟨a,b,u,hab,hua,hub,hn,hm⟩ := h
      exact hfree (fixed_mesh_K7_of_weak_tEdge hG hexp hab hua hub hn hm)
  rcases fixed_mesh_bridge_assignment_or_tripod hexp M pair with h | htri
  · exact h
  obtain ⟨a,b,c,hab,hbc,hca,hab',hbc',hca',hno,hm⟩ := htri
  have hK : ({a,b,c} : Set A.Vertex).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a,b,c,hab,hca.symm,hbc,rfl⟩
  have hpair : ({a,b,c} : Set A.Vertex).Pairwise (Confluent A.disks) := by
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hn
    all_goals first
      | exact (hn rfl).elim
      | exact hab' | exact hab'.symm | exact hbc' | exact hbc'.symm | exact hca' | exact hca'.symm
  have hnone (C : A.graph.Subgraph) (hC : C ∈ A.disks) :
      ¬ ({a,b,c} : Set A.Vertex) ⊆ C.verts :=
    fun h => hno C hC ⟨h (Or.inl rfl),h (Or.inr (Or.inl rfl)),h (Or.inr (Or.inr rfl))⟩
  obtain ⟨B,hB,h⟩ := fixed_mesh_triad_descent hexp hK hpair hnone hm
  exfalso
  apply hfree
  rcases h with ⟨a,b,u,hab,hua,hub,hn,hm⟩ | ⟨v,hv,hm⟩
  · exact fixed_mesh_K7_of_weak_tEdge hG hB hab hua hub hn hm
  · obtain ⟨C,hC,_,hc⟩ :=
      fixed_mesh_branch_cross_of_twin hB hG hfree hv ((cubicTwin_minor_addTripod v).trans hm)
    exact fixed_mesh_K7_of_branch_cross hC hG hc

/-- Once branch crosses have been excluded, a counterexample to the
extension conclusion must have a crossed patch of a split-saturated
subdivision with rigid bridges. -/
theorem fixed_mesh_locallyPlanar_or_rigid_patch (hG : WeaklyFourConnected G)
    (hminor : IsMinor (kleinMesh 4) G) (hfree : ¬ HasK7Minor G) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨
      ∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A ∧ HasSplitSaturatedCrossedPatch A G := by
  rcases fixed_mesh_locallyPlanar_or_cross hG hminor hfree with h | ⟨A,hA,h | h⟩
  · exact Or.inl h
  · exact (hfree (fixed_mesh_K7_of_branch_cross hA hG h)).elim
  · exact Or.inr ⟨A,hA,h⟩

end Paper2.Surfaces.KleinSquareMesh
