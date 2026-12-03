module

public import Paper2.Surfaces.KleinFacialDisks
public import Paper2.Surfaces.KleinFixedDoubleSplits
public import Paper2.Surfaces.KleinFixedJumps
public import Paper2.Surfaces.KleinFixedSplits

/-! The fixed four-column mesh in the Klein-bottle exclusion. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open HegdeThomas SimpleGraph Set

/-- All Hegde–Thomas enlargements of the four-column Klein triangulation
contain a complete minor of order seven. -/
theorem fixed_mesh_enlargement_hasK7Minor {W : Type} {E : SimpleGraph W}
    (h : Enlargement (TriangularDisks (kleinMesh 4)) E) : HasK7Minor E := by
  have hsize : 6 < order (Fin 4 × Fin 8) := by simp
  apply h.triangular_cases hsize (fun _ hc => hc.2.1.le) (fun _ hc => hc.2.2)
  · intro u v hne hn
    refine fixed_mesh_jump_hasK7Minor u v hne fun hadj => ?_
    have hcount := (triangular_disks (j := 4) le_rfl).2.1 s(u,v) hadj
    have hnonempty : Set.Nonempty {C ∈ TriangularDisks (kleinMesh 4) |
        s(u,v) ∈ C.edgeSet} :=
      Set.nonempty_of_ncard_ne_zero (by rw [hcount]; decide)
    obtain ⟨C,hC,he⟩ := hnonempty
    exact hn ⟨C,hC,C.edge_vert he,C.edge_vert (C.symm.symm _ _ he)⟩
  · exact fun _ S hS => fixed_mesh_split_hasK7Minor S hS
  · exact fixed_mesh_doubleSplit_hasK7Minor

/-- Theorem 3.2 for the four-column mesh follows from realising the
locally planar extensions of its facial disk system. -/
theorem fixed_klein_exclusion_of_local_realisation (ext : SurfaceExternalInputs)
    (hEmbed : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G → HasSurfaceEmbedding .klein G) :
    KleinTriangulationExclusion :=
  klein_exclusion_of_mesh ext le_rfl fixed_mesh_enlargement_hasK7Minor hEmbed

end Paper2.Surfaces.KleinSquareMesh
