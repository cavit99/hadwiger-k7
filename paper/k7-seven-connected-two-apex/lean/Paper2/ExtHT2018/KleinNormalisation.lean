module

public import Paper2.ExtHT2018.PatchNormalise
public import Paper2.ExtHT2018.WeaklyFreePatch
public import Paper2.ExtHT2018.NoExpansionJumps

/-! Normalise a crossed patch of a split-saturated Klein expansion. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- In a weakly four-connected host without a complete minor of order
seven, failure of the extension conclusion gives a tripod in some
subdivision of a split-saturated conforming expansion. -/
theorem fixed_mesh_locallyPlanar_or_expanded_tripod (hG : WeaklyFourConnected G)
    (hmesh : IsMinor (kleinMesh 4) G) (hfree : ¬ HasK7Minor G) :
    HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G ∨
    ∃ A : GraphWithDisks, Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A ∧
      (∀ (v : A.Vertex) (S : Split A.graph v), ¬ IsMinor S.graph G) ∧
      ∃ M : Subdivision A.graph G, Nonempty (M.Tripod) := by
  rcases fixed_mesh_locallyPlanar_or_rigid_patch hG hmesh hfree with h | ⟨A,hexp,hmax,M,hrigid,assign,hAssign,_⟩
  · exact Or.inl h
  rcases fixed_mesh_locallyPlanar_or_expansion_patch_walk hG hexp M assign hAssign with h | ⟨C,hC,r,R,hR,hRC,hCross⟩
  · exact Or.inl h
  obtain ⟨hfinite,hCircuits⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  let _ : Finite A.Vertex := hfinite
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  have hdegree := (finite_minDegree_of_expansion hexp hmin).2
  rcases M.normalise_crossed_patch (hCircuits C hC) hdegree hrigid assign (fun B => (hAssign B).2)
      R hR hRC hCross with hWeak | hTripod | ⟨v,hSplit | hTwin⟩
  · exact (hfree (fixed_mesh_K7_of_clean_weakly_free_cross hG hexp hmax M hC hWeak)).elim
  · exact Or.inr ⟨A,hexp,hmax,M,hTripod⟩
  · obtain ⟨S,hS⟩ := hSplit
    exact (hmax v S hS).elim
  · obtain ⟨B,hB,_,hCross⟩ := fixed_mesh_branch_cross_of_twin hexp hG hfree hTwin.1 hTwin.2
    exact (hfree (fixed_mesh_K7_of_branch_cross hB hG hCross)).elim

end Paper2.Surfaces.KleinSquareMesh
