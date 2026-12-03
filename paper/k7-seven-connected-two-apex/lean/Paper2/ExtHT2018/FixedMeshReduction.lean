module

public import Paper2.ExtHT2018.TEdgeDescent
public import Paper2.ExtHT2018.BridgeTriads
public import Paper2.ExtHT2018.ExpandedPatches
public import Paper2.ExtHT2018.RigidBridges
public import Paper2.ExtHT2018.FixedMeshTwins

/-! Reduce the fixed-mesh extension problem to cubic twins and crossed
patches of a split-saturated subdivision. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

private abbrev base : GraphWithDisks :=
  ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩

/-- A crossed patch in a subdivision with rigid bridges and no
further split minor in the host. -/
def HasSplitSaturatedCrossedPatch (A : GraphWithDisks) {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ (v : A.Vertex) (S : Split A.graph v), ¬ IsMinor S.graph G) ∧
  ∃ M : Subdivision A.graph G,
    (∀ B, IsBridge (M.image ⊤) B → M.RigidBridge B) ∧
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      (∀ B, assign B ∈ M.image '' A.disks ∧ B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts) ∧
      ∃ C ∈ M.image '' A.disks, ∃ T : List V,
        {x | x ∈ T} = C.verts ∧
        (∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1,e.2) = s(u,v)) ∧
        HP25.IsCycleList (bridgePatch assign C).spanningCoe T ∧
        HP25.IsCrossed (bridgePatch assign C).spanningCoe T

/-- If a weakly four-connected host has the fixed mesh as a minor and
has no complete minor of order seven, it has a locally planar extension,
a cubic twin minor of a conforming expansion, or a crossed facial patch
of a split-saturated conforming subdivision. -/
theorem fixed_mesh_locallyPlanar_or_twin_or_cross {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (hmesh : IsMinor (kleinMesh 4) G) (hfree : ¬ HasK7Minor G) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨
    (∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A ∧
      ∃ v : A.Vertex, (A.graph.neighborSet v).ncard = 3 ∧ IsMinor (cubicTwin A.graph v) G) ∨
    ∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A ∧
      HasSplitSaturatedCrossedPatch A G := by
  classical
  obtain ⟨A,hexp,⟨M₀⟩,hmax⟩ := fixed_mesh_maximal_conforming_subdivision hfree hmesh
  obtain ⟨P⟩ := exists_expansionProjection hexp
  have third (a b : A.Vertex) : ∃ w, w ≠ a ∧ w ≠ b := by
    let X : Set (Vertex 4) := {P.project a,P.project b}
    have hn : ¬ univ ⊆ X := by
      intro h
      have h₁ := Set.ncard_le_ncard h
      have h₂ : X.ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      have h₃ : (univ : Set (Vertex 4)).ncard = 32 := by simp
      omega
    obtain ⟨c,_,hc⟩ := Set.not_subset.mp hn
    obtain ⟨⟨w,hw⟩⟩ := (P.connected c).nonempty
    exact ⟨w,fun e => hc (Or.inl (hw.symm.trans (congrArg P.project e))),
      fun e => hc (Or.inr (hw.symm.trans (congrArg P.project e)))⟩
  obtain ⟨M,hrigid⟩ := Subdivision.exists_rigid_subdivision hG.1 M₀ third
  by_cases htwin : ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep base B ∧
      ∃ v : B.Vertex, (B.graph.neighborSet v).ncard = 3 ∧ IsMinor (cubicTwin B.graph v) G
  · exact Or.inr (Or.inl htwin)
  have pair (B : G.Subgraph) (hB : IsBridge (M.image ⊤) B)
      (x : V) (hx : x ∈ B.verts ∩ (M.image ⊤).verts)
      (y : V) (hy : y ∈ B.verts ∩ (M.image ⊤).verts) (hxy : x ≠ y) :
      Confluent (M.image '' A.disks) x y := by
    by_contra hno
    obtain ⟨p,hp,hclean⟩ := hB.exists_attachment_path hx hy hxy
    rcases fixed_mesh_expansion_jump_or_tEdge hexp M hx.2 hy.2 hxy p hp hclean hno with h | h
    · exact hfree h
    · obtain ⟨a,b,u,hab,hua,hub,hn,hm⟩ := h
      exact htwin (fixed_mesh_tEdge_descent hexp hfree hab hua hub hn hm)
  rcases fixed_mesh_bridge_assignment_or_tripod hexp M pair with ⟨assign,hassign⟩ | htri
  · rcases fixed_mesh_locallyPlanar_or_expansion_patch_cross hG hexp M assign hassign with hp | hc
    · exact Or.inl hp
    · exact Or.inr (Or.inr ⟨A,hexp,hmax,M,hrigid,assign,hassign,hc⟩)
  · obtain ⟨a,b,c,hab,hbc,hca,hab',hbc',hca',hno,hm⟩ := htri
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
    apply htwin
    rcases h with ⟨a,b,u,hab,hua,hub,hn,hm⟩ | ⟨v,hv,hm⟩
    · exact fixed_mesh_tEdge_descent hB hfree hab hua hub hn hm
    · exact ⟨B,hB,v,hv,(cubicTwin_minor_addTripod v).trans hm⟩

/-- The two remaining kinds of obstruction are a branch cross minor
and a crossed patch in a split-saturated subdivision. -/
theorem fixed_mesh_locallyPlanar_or_cross {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (hmesh : IsMinor (kleinMesh 4) G) (hfree : ¬ HasK7Minor G) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨
      ∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
          ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A ∧
        (HasBranchCross A G ∨ HasSplitSaturatedCrossedPatch A G) := by
  rcases fixed_mesh_locallyPlanar_or_twin_or_cross hG hmesh hfree with h | ⟨A,hA,v,hv,hm⟩ | ⟨A,hA,h⟩
  · exact Or.inl h
  · obtain ⟨B,hB,_,h⟩ := fixed_mesh_branch_cross_of_twin hA hG hfree hv hm
    exact Or.inr ⟨B,hB,Or.inl h⟩
  · exact Or.inr ⟨A,hA,Or.inr h⟩

end Paper2.Surfaces.KleinSquareMesh
